module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Lean

/-! # Declaration, witness and dependency checks used by aurora-lint -/
public section
open Lean

namespace Aurora.Lint

def allowedAxioms : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

def forbiddenTrustHooks : Array Name :=
  #[``sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]

def partialAllowlist : NameSet := {}
def externAllowlist : NameSet := {}
def implementedByAllowlist : NameSet := {}
/-- Pin the defining module, proof and both ends of each compiler rewrite. -/
def csimpAllowlist : List (Name × Name × Name × Name) :=
  [(`Aurora.Hardware.Silicon.AnvilTimeline, `Aurora.Hardware.checkAnvilPath_csimp,
    `Aurora.Hardware.checkAnvilPath, `Aurora.Hardware.checkAnvilPathFast),
   (`Aurora.Proof.VoleInTheHead, `Aurora.Proof.VoleInTheHead.memoShares_csimp,
    `Aurora.Proof.VoleInTheHead.memoShares, `Aurora.Proof.VoleInTheHead.unmemoized),
   (`Aurora.Proof.VoleInTheHead, `Aurora.Proof.VoleInTheHead.prove_csimp,
    `Aurora.Proof.VoleInTheHead.prove, `Aurora.Proof.VoleInTheHead.proveFast),
   (`Aurora.Proof.VoleInTheHead, `Aurora.Proof.VoleInTheHead.verify_csimp,
    `Aurora.Proof.VoleInTheHead.verify, `Aurora.Proof.VoleInTheHead.verifyFast),
   (`Aurora.Proof.VoleInTheHead, `Aurora.Proof.VoleInTheHead.Keccak.expand_csimp,
    `Aurora.Proof.VoleInTheHead.Keccak.expand, `Aurora.Proof.VoleInTheHead.Keccak.expandFast),
   (`Aurora.Proof.VoleInTheHead, `Aurora.Proof.VoleInTheHead.routedProve_csimp,
    `Aurora.Proof.VoleInTheHead.routedProve, `Aurora.Proof.VoleInTheHead.routedProveFast),
   (`Aurora.Proof.VoleInTheHead, `Aurora.Proof.VoleInTheHead.routedVerify_csimp,
    `Aurora.Proof.VoleInTheHead.routedVerify, `Aurora.Proof.VoleInTheHead.routedVerifyFast),
   (`Aurora.HolMeta.OpenTheoryRules, `Aurora.HolMeta.Term.wf_csimp,
    `Aurora.HolMeta.Term.wf, `Aurora.HolMeta.Term.wfFast),
   (`Aurora.OS.Storage.CodewordZnsRecovery, `Aurora.OS.Storage.Anchor.valid_csimp,
    `Aurora.OS.Storage.Anchor.valid, `Aurora.OS.Storage.Anchor.validFast),
   (`Aurora.OS.Storage.CodewordZnsRecovery, `Aurora.OS.Storage.appendStage_csimp,
    `Aurora.OS.Storage.appendStage, `Aurora.OS.Storage.appendStageFast),
   (`Aurora.Exec.KeccakGkr384.Accelerate, `Aurora.Exec.KeccakGkr384.proveRound_eq,
    `Aurora.Exec.KeccakGkr384.proveRound, `Aurora.Exec.KeccakGkr384.proveRoundArray),
   (`Aurora.Exec.KeccakGkr384.Finish, `Aurora.Exec.KeccakGkr384.finishColumns_csimp,
    `Aurora.Exec.KeccakGkr384.finishColumns, `Aurora.Exec.KeccakGkr384.finishColumnsCached),
   (`Aurora.Exec.KeccakGkr384.Reduction, `Aurora.Exec.KeccakGkr384.Claim.check_eq,
    `Aurora.Exec.KeccakGkr384.Claim.check, `Aurora.Exec.KeccakGkr384.Claim.checkFactored),
   (`Aurora.Exec.KeccakGkr384.Sumcheck, `Aurora.Exec.KeccakGkr384.proveLayer_csimp,
    `Aurora.Exec.KeccakGkr384.proveLayer, `Aurora.Exec.KeccakGkr384.proveLayerArray),
   (`Aurora.Core.BunchedUmem.ViewPcm, `Aurora.Core.Umem.uniqueResourceIds_csimp,
    `Aurora.Core.Umem.uniqueResourceIds, `Aurora.Core.Umem.checkResourceIdsUnique),
   (`Aurora.Core.JudgeSpec.ArenaView, `Aurora.Core.ABT.KernelArena.cam_csimp,
    `Aurora.Core.ABT.KernelArena.cam, `Aurora.Core.ABT.KernelArena.camFast),
   (`Aurora.Core.JudgeSpec.ArenaIntern, `Aurora.Core.ABT.HomoiconicArena.nodeCount_csimp,
    `Aurora.Core.ABT.HomoiconicArena.nodeCount, `Aurora.Core.ABT.HomoiconicArena.nodeCountFast),
   (`Aurora.Core.JudgeSpec.ArenaIntern, `Aurora.Core.ABT.HomoiconicArena.internABTChecked_csimp,
    `Aurora.Core.ABT.HomoiconicArena.internABT?, `Aurora.Core.ABT.HomoiconicArena.internABTCheckedFast),
   (`Aurora.Core.ABTAndCAM.Substitution, `Aurora.Core.ABT.substAt_csimp,
    `Aurora.Core.ABT.substAt, `Aurora.Core.ABT.substAtMemo),
   (`Aurora.Core.ABTAndCAM.KernelIntern, `Aurora.Core.ABT.HomoiconicArena.readAt_csimp,
    `Aurora.Core.ABT.HomoiconicArena.readAt, `Aurora.Core.ABT.HomoiconicArena.readAtFast),
   (`Aurora.Core.ABTAndCAM.Unfolding, `Aurora.Core.ABT.evalControlled_csimp,
    `Aurora.Core.ABT.evalControlled, `Aurora.Core.ABT.evalControlledFast),
   (`Aurora.Core.DependentTyping.Checker, `Aurora.Core.DependentTyping.Checked.stage_csimp,
    `Aurora.Core.DependentTyping.Checked.stage, `Aurora.Core.DependentTyping.Checked.stageFast),
   (`Aurora.Core.ArenaDecoder, `Aurora.Core.ArenaDecoder.readTree_csimp,
    `Aurora.Core.ArenaDecoder.readTree, `Aurora.Core.ArenaDecoder.readTreeFast),
   (`Aurora.Core.ArenaDecoder, `Aurora.Core.ArenaDecoder.runPublic_csimp,
    `Aurora.Core.ArenaDecoder.runPublic, `Aurora.Core.ArenaDecoder.runPublicFast),
   (`Aurora.Core.Syntax, `Aurora.Core.Syntax.evalArenaState_csimp,
    `Aurora.Core.Syntax.evalArenaState, `Aurora.Core.Syntax.evalArenaStateFast),
   (`Aurora.Core.Syntax, `Aurora.Core.Syntax.evalPublicArena_csimp,
    `Aurora.Core.Syntax.evalPublicArena?, `Aurora.Core.Syntax.evalPublicArenaFast),
   (`Aurora.Lithium.Judges, `Aurora.Lithium.sortMonom_csimp,
    `Aurora.Lithium.sortMonom, `Aurora.Lithium.sortMonomFast),
   (`Aurora.Lithium.Judges, `Aurora.Lithium.mergeSortedNat_csimp,
    `Aurora.Lithium.mergeSortedNat, `Aurora.Lithium.mergeSortedNatFast),
   (`Aurora.Lithium.Judges, `Aurora.Lithium.polyNorm_csimp,
    `Aurora.Lithium.polyNorm, `Aurora.Lithium.polyNormFast),
   (`Aurora.Meta.Stage, `Aurora.Meta.Stage.QuadAffForm.collectTerms_csimp,
    `Aurora.Meta.Stage.QuadAffForm.collectTerms, `Aurora.Meta.Stage.QuadAffForm.collectTermsFast),
   (`Aurora.Rewrite.EqSat.Core, `Aurora.Rewrite.EqSat.EGraph.addTerm_csimp,
    `Aurora.Rewrite.EqSat.EGraph.addTerm, `Aurora.Rewrite.EqSat.EGraph.addTermFast),
   (`Aurora.Rewrite.EqSat.Core, `Aurora.Rewrite.EqSat.EGraph.extract_csimp,
    `Aurora.Rewrite.EqSat.EGraph.extract, `Aurora.Rewrite.EqSat.EGraph.extractFast),
   (`Aurora.Rewrite.EqSat.Closure, `Aurora.Rewrite.EqSat.EGraph.rebuild_csimp,
    `Aurora.Rewrite.EqSat.EGraph.rebuild, `Aurora.Rewrite.EqSat.EGraph.rebuildFast),
   (`Aurora.Lithium.SymExec, `Aurora.Lithium.Sym.checkReturns_csimp,
    `Aurora.Lithium.Sym.checkReturns, `Aurora.Lithium.Sym.checkReturnsFast),
   (`Aurora.Lithium.SymExec, `Aurora.Lithium.Sym.sexec_csimp,
    `Aurora.Lithium.Sym.sexec, `Aurora.Lithium.Sym.sexecFast),
   (`Aurora.Core.JudgeSpec.ConvTape, `Aurora.Core.Judge.evalPrim64_csimp,
    `Aurora.Core.Judge.evalPrim64, `Aurora.Core.Judge.evalPrim64Fast),
   (`Aurora.Core.Polygraph.GuiraudSweep, `Aurora.Core.Polygraph.guiraudBiBoxesHeat_csimp,
    `Aurora.Core.Polygraph.guiraudBiBoxesHeat, `Aurora.Core.Polygraph.guiraudBiBoxesHeatFast),
   (`Aurora.MicroKernel.AurmArena, `Aurora.MicroKernel.AuroracMicro.nodesDistinct_csimp,
    `Aurora.MicroKernel.AuroracMicro.nodesDistinct, `Aurora.MicroKernel.AuroracMicro.nodesDistinctFast),
   (`Aurora.MicroKernel.AurmArenaView, `Aurora.MicroKernel.AuroracMicro.isCamArenaNodes_csimp,
    `Aurora.MicroKernel.AuroracMicro.isCamArenaNodes, `Aurora.MicroKernel.AuroracMicro.isCamArenaNodesFast),
   (`Aurora.MicroKernel.AurmArena, `Aurora.MicroKernel.AuroracMicro.readbackEq_csimp,
    `Aurora.MicroKernel.AuroracMicro.readbackEq, `Aurora.MicroKernel.AuroracMicro.readbackEqFast),
   (`Aurora.OS.Evolution.OrderedC4, `Aurora.OS.Evolution.C4.merge_csimp,
    `Aurora.OS.Evolution.C4.merge, `Aurora.OS.Evolution.C4.mergeFast),
   (`Aurora.OS.Evolution.OrderedC4, `Aurora.OS.Evolution.C4.uniqueOrder_csimp,
    `Aurora.OS.Evolution.C4.uniqueOrder, `Aurora.OS.Evolution.C4.uniqueOrderFast),
   (`Aurora.Core.Polygraph.GuiraudResource, `Aurora.Core.Polygraph.scheduledHeat_csimp,
    `Aurora.Core.Polygraph.scheduledHeat, `Aurora.Core.Polygraph.scheduledHeatFast),
   (`Aurora.Core.ABTAndCAM.Digest, `Aurora.Core.ABT.bindWordBlocks_csimp,
    `Aurora.Core.ABT.bindWordBlocks, `Aurora.Core.ABT.bindWordBlocksFast),
   (`Aurora.Core.JudgeSpec.ConvDag, `Aurora.Core.Judge.checkConvDag_csimp,
    `Aurora.Core.Judge.checkConvDag, `Aurora.Core.Judge.checkConvDagMemo),
   (`Aurora.Core.JudgeSpec.DerivDag, `Aurora.Core.Judge.checkDerivDag_csimp,
    `Aurora.Core.Judge.checkDerivDag, `Aurora.Core.Judge.checkDerivDagMemo),
   (`Aurora.Core.HypergraphStackEval, `Aurora.Core.OpenHypergraph.evalRegime_csimp,
    `Aurora.Core.OpenHypergraph.evalRegime, `Aurora.Core.OpenHypergraph.evalRegimeArray),
   (`Aurora.Prelude.BoundedXor, `Aurora.Prelude.BoundedXor.bvXor_csimp,
    `Aurora.Prelude.BoundedXor.bvXor, `BitVec.xor),
   (`Aurora.Prelude.BoundedXor, `Aurora.Prelude.boundedAnd_csimp,
    `Aurora.Prelude.boundedAnd, `BitVec.and),
   (`Aurora.Prelude.BoundedXor, `Aurora.Prelude.boundedOr_csimp,
    `Aurora.Prelude.boundedOr, `BitVec.or),
   (`Aurora.Prelude.BoundedXor, `Aurora.Prelude.boundedXor64_csimp,
    `Aurora.Prelude.boundedXor64, `UInt64.xor),
   (`Aurora.Prelude.BoundedXor, `Aurora.Prelude.boundedAnd64_csimp,
    `Aurora.Prelude.boundedAnd64, `UInt64.land),
   (`Aurora.Prelude.BoundedXor, `Aurora.Prelude.boundedOr64_csimp,
    `Aurora.Prelude.boundedOr64, `UInt64.lor),
   (`Aurora.Prelude.BoundedXor, `Aurora.Prelude.boundedNot64_csimp,
    `Aurora.Prelude.boundedNot64, `UInt64.complement),
   (`Aurora.Proof.MBP, `Aurora.Proof.MBP.finRange_csimp,
    `Aurora.Proof.MBP.finRange, `Aurora.Proof.MBP.finRangeFast),
   (`Aurora.Proof.MBP, `Aurora.Proof.MBP.finSum_csimp,
    `Aurora.Proof.MBP.finSum, `Aurora.Proof.MBP.finSumFast),
   (`Aurora.Proof.PresSquares, `Aurora.Proof.PresSquares.runUnaryBool_csimp,
    `Aurora.Proof.PresSquares.runUnaryBool, `Aurora.Proof.PresSquares.runUnaryBoolArray),
   (`Aurora.Proof.PresSquares, `Aurora.Proof.PresSquares.evalUnaryMleFast_csimp,
    `Aurora.Proof.PresSquares.evalUnaryMleFast, `Aurora.Proof.PresSquares.evalUnaryMleArray),
   (`Aurora.Protocol.Custody.JortsAndPir, `Aurora.Protocol.CustodyAndSettlement.epochPirServerAnswer_csimp,
    `Aurora.Protocol.CustodyAndSettlement.epochPirServerAnswer, `Aurora.Protocol.CustodyAndSettlement.epochPirServerAnswerFast),
   (`Aurora.Proof.SableMoeBlock.Hybrid, `Aurora.Proof.SableMoeBlock.HybridTrace.collect_csimp,
    `Aurora.Proof.SableMoeBlock.HybridTrace.collect, `Aurora.Proof.SableMoeBlock.HybridTrace.collectFast),
   (`Aurora.Proof.SableMoeBlock, `Aurora.Proof.SableMoeBlock.activationClaim_csimp,
    `Aurora.Proof.SableMoeBlock.activationClaim, `Aurora.Proof.SableMoeBlock.activationClaimFast),
   (`Aurora.Proof.SableMoeBlock, `Aurora.Proof.SableMoeBlock.projectSableMoeLayer_csimp,
    `Aurora.Proof.SableMoeBlock.projectSableMoeLayer, `Aurora.Proof.SableMoeBlock.projectSableMoeLayerFast),
   (`Aurora.Proof.MoeFold.SableAccumulator, `Aurora.Proof.MoeFold.appendSableLayers_csimp,
    `Aurora.Proof.MoeFold.appendSableLayers, `Aurora.Proof.MoeFold.appendSableLayersFast),
   (`Aurora.Proof.MoeFold.SableAccumulator, `Aurora.Proof.MoeFold.runSableAccumulator_csimp,
    `Aurora.Proof.MoeFold.runSableAccumulator, `Aurora.Proof.MoeFold.runSableAccumulatorFast),
   (`Aurora.Rewrite.SlottedEGraph, `Aurora.Rewrite.Slotted.slotInter_csimp,
    `Aurora.Rewrite.Slotted.slotInter, `Aurora.Rewrite.Slotted.slotInterFast),
   (`Aurora.Rewrite.SlottedEGraph, `Aurora.Rewrite.Slotted.slotSubset_csimp,
    `Aurora.Rewrite.Slotted.slotSubset, `Aurora.Rewrite.Slotted.slotSubsetFast),
   (`Aurora.Rewrite.SlottedEGraph, `Aurora.Rewrite.Slotted.slotNodup_csimp,
    `Aurora.Rewrite.Slotted.slotNodup, `Aurora.Rewrite.Slotted.slotNodupFast),
   (`Aurora.Rewrite.SlottedEGraph, `Aurora.Rewrite.Slotted.SlotMap.comp_csimp,
    `Aurora.Rewrite.Slotted.SlotMap.comp, `Aurora.Rewrite.Slotted.SlotMap.compFast),
   (`Aurora.Rewrite.SlottedEGraph, `Aurora.Rewrite.Slotted.SlotMap.restrict_csimp,
    `Aurora.Rewrite.Slotted.SlotMap.restrict, `Aurora.Rewrite.Slotted.SlotMap.restrictFast),
   (`Aurora.Rewrite.SlottedEGraph, `Aurora.Rewrite.Slotted.SlottedEGraph.validInvocation_csimp,
    `Aurora.Rewrite.Slotted.SlottedEGraph.validInvocation, `Aurora.Rewrite.Slotted.SlottedEGraph.validInvocationFast),
   (`Aurora.Rewrite.SlottedEGraph, `Aurora.Rewrite.Slotted.SlottedEGraph.callerSlots_csimp,
    `Aurora.Rewrite.Slotted.SlottedEGraph.callerSlots, `Aurora.Rewrite.Slotted.SlottedEGraph.callerSlotsFast),
   (`Aurora.Rewrite.SlottedEGraph, `Aurora.Rewrite.Slotted.SlottedEGraph.validGenerator_csimp,
    `Aurora.Rewrite.Slotted.SlottedEGraph.validGenerator, `Aurora.Rewrite.Slotted.SlottedEGraph.validGeneratorFast),
   (`Aurora.Rewrite.SlottedEGraph, `Aurora.Rewrite.Slotted.SlottedEGraph.expandGroup_csimp,
    `Aurora.Rewrite.Slotted.SlottedEGraph.expandGroup, `Aurora.Rewrite.Slotted.SlottedEGraph.expandGroupFast),
   (`Aurora.Rewrite.SlottedEGraph, `Aurora.Rewrite.Slotted.SlottedEGraph.closeGroup_csimp,
    `Aurora.Rewrite.Slotted.SlottedEGraph.closeGroup, `Aurora.Rewrite.Slotted.SlottedEGraph.closeGroupFast),
   (`Aurora.Rewrite.SlottedEGraph, `Aurora.Rewrite.Slotted.SlottedEGraph.numberShape_csimp,
    `Aurora.Rewrite.Slotted.SlottedEGraph.numberShape, `Aurora.Rewrite.Slotted.SlottedEGraph.numberShapeFast),
   (`Aurora.Rewrite.SlottedEGraph, `Aurora.Rewrite.Slotted.SlottedEGraph.childOrbit_csimp,
    `Aurora.Rewrite.Slotted.SlottedEGraph.childOrbit, `Aurora.Rewrite.Slotted.SlottedEGraph.childOrbitFast),
   (`Aurora.Rewrite.SlottedEGraph, `Aurora.Rewrite.Slotted.SlottedEGraph.shapeAlternatives_csimp,
    `Aurora.Rewrite.Slotted.SlottedEGraph.shapeAlternatives, `Aurora.Rewrite.Slotted.SlottedEGraph.shapeAlternativesFast),
   (`Aurora.Rewrite.SlottedEGraph, `Aurora.Rewrite.Slotted.SlottedEGraph.lookupShape_csimp,
    `Aurora.Rewrite.Slotted.SlottedEGraph.lookupShape?, `Aurora.Rewrite.Slotted.SlottedEGraph.lookupShapeFast),
   (`Aurora.Rewrite.SlottedEGraph, `Aurora.Rewrite.Slotted.SlottedEGraph.shapeSymmetries_csimp,
    `Aurora.Rewrite.Slotted.SlottedEGraph.shapeSymmetries, `Aurora.Rewrite.Slotted.SlottedEGraph.shapeSymmetriesFast),
   (`Aurora.Rewrite.HypergraphMatch, `Aurora.Rewrite.isConvexSubgraphMorphism_csimp,
    `Aurora.Rewrite.isConvexSubgraphMorphism, `Aurora.Rewrite.isConvexSubgraphMorphismFast),
   (`Aurora.Rewrite.HypergraphFind, `Aurora.Rewrite.matchCandidates_csimp,
    `Aurora.Rewrite.matchCandidates, `Aurora.Rewrite.matchCandidatesFast),
   (`Aurora.Rewrite.HypergraphFind, `Aurora.Rewrite.findMatch?_csimp,
    `Aurora.Rewrite.findMatch?, `Aurora.Rewrite.findMatchFast?),
   (`Aurora.Rewrite.HypergraphFind, `Aurora.Rewrite.findMatches_csimp,
    `Aurora.Rewrite.findMatches, `Aurora.Rewrite.findMatchesFast),
   (`Aurora.Rewrite.HypergraphDrive, `Aurora.Rewrite.declsAt_csimp,
    `Aurora.Rewrite.declsAt, `Aurora.Rewrite.declsAtFast),
   (`Aurora.Rewrite.Supercompile, `Aurora.Rewrite.Supercompile.homeoEmbed_csimp,
    `Aurora.Rewrite.Supercompile.homeoEmbed, `Aurora.Rewrite.Supercompile.homeoEmbedFast),
   (`Aurora.Rewrite.Supercompile, `Aurora.Rewrite.Supercompile.substLeftOfBinds_csimp,
    `Aurora.Rewrite.Supercompile.substLeftOfBinds, `Aurora.Rewrite.Supercompile.substLeftFast),
   (`Aurora.Rewrite.Supercompile, `Aurora.Rewrite.Supercompile.substRightOfBinds_csimp,
    `Aurora.Rewrite.Supercompile.substRightOfBinds, `Aurora.Rewrite.Supercompile.substRightFast),
   (`Aurora.Rewrite.Supercompile, `Aurora.Rewrite.Supercompile.evalResidualLoop_csimp,
    `Aurora.Rewrite.Supercompile.evalResidualLoop, `Aurora.Rewrite.Supercompile.evalResidualLoopFast),
   (`Aurora.Rewrite.SupercompileStep, `Aurora.Rewrite.Drive.envOf_csimp,
    `Aurora.Rewrite.Drive.envOf, `Aurora.Rewrite.Drive.envOfFast),
   (`Aurora.Rewrite.SupercompileDrive, `Aurora.Rewrite.Drive.SymVal.words_csimp,
    `Aurora.Rewrite.Drive.SymVal.words, `Aurora.Rewrite.Drive.SymVal.wordsFast),
   (`Aurora.Rewrite.SupercompileDrive, `Aurora.Rewrite.Drive.thetaOf_csimp,
    `Aurora.Rewrite.Drive.thetaOf, `Aurora.Rewrite.Drive.thetaOfFast),
   (`Aurora.Rewrite.SupercompileDrive, `Aurora.Rewrite.Drive.driveNode_csimp,
    `Aurora.Rewrite.Drive.driveNode, `Aurora.Rewrite.Drive.driveNodeFast),
   (`Aurora.Rewrite.SlottedEGraph, `Aurora.Rewrite.Slotted.SlottedEGraph.minimizeShape_csimp,
    `Aurora.Rewrite.Slotted.SlottedEGraph.minimizeShape, `Aurora.Rewrite.Slotted.SlottedEGraph.minimizeShapeFast),
   (`Aurora.Rewrite.SlottedEGraph, `Aurora.Rewrite.Slotted.SlottedEGraph.addENode_csimp,
    `Aurora.Rewrite.Slotted.SlottedEGraph.addENode, `Aurora.Rewrite.Slotted.SlottedEGraph.addENodeFast),
   (`Aurora.Rewrite.SlottedEGraph, `Aurora.Rewrite.Slotted.SlotMap.withAction_csimp,
    `Aurora.Rewrite.Slotted.SlotMap.withAction, `Aurora.Rewrite.Slotted.SlotMap.withActionFast),
   (`Aurora.Rewrite.SlottedEGraph, `Aurora.Rewrite.Slotted.SlottedEGraph.orbitInterior_csimp,
    `Aurora.Rewrite.Slotted.SlottedEGraph.orbitInterior, `Aurora.Rewrite.Slotted.SlottedEGraph.orbitInteriorFast),
   (`Aurora.Rewrite.SlottedEGraph, `Aurora.Rewrite.Slotted.SlottedEGraph.equivAppliedId_csimp,
    `Aurora.Rewrite.Slotted.SlottedEGraph.equivAppliedId, `Aurora.Rewrite.Slotted.SlottedEGraph.equivAppliedIdFast),
   (`Aurora.Rewrite.SlottedEGraph, `Aurora.Rewrite.Slotted.SlottedEGraph.keepSlots_csimp,
    `Aurora.Rewrite.Slotted.SlottedEGraph.keepSlots, `Aurora.Rewrite.Slotted.SlottedEGraph.keepSlotsFast),
   (`Aurora.Rewrite.SupercompileDrive, `Aurora.Rewrite.Drive.norm_csimp,
    `Aurora.Rewrite.Drive.norm, `Aurora.Rewrite.Drive.normFast),
   (`Aurora.Rewrite.SupercompileDrive, `Aurora.Rewrite.Drive.belowW_csimp,
    `Aurora.Rewrite.Drive.belowW, `Aurora.Rewrite.Drive.belowWFast),
   (`Aurora.Rewrite.HypergraphFind, `Aurora.Rewrite.Find.searchOrder_csimp,
    `Aurora.Rewrite.Find.searchOrder, `Aurora.Rewrite.Find.searchOrderFast),
   (`Aurora.Rewrite.HypergraphDrive, `Aurora.Rewrite.firstStep_csimp,
    `Aurora.Rewrite.firstStep, `Aurora.Rewrite.firstStepFast),
   (`Aurora.Rewrite.CutAssign, `Aurora.Rewrite.CutAssign.cutRbrDelta_csimp,
    `Aurora.Rewrite.CutAssign.cutRbrDelta, `Aurora.Rewrite.CutAssign.cutRbrDeltaFast),
   (`Aurora.Proof.TensorCarryKeyWeight, `Aurora.Proof.TensorCarryKeyWeight.suffix_csimp,
    `Aurora.Proof.TensorCarryKeyWeight.suffix, `Aurora.Proof.TensorCarryKeyWeight.suffixIndexed),
   (`Aurora.Proof.TensorCarryKeyWeight, `Aurora.Proof.TensorCarryKeyWeight.progressionMLE_csimp,
    `Aurora.Proof.TensorCarryKeyWeight.progressionMLE, `Aurora.Proof.TensorCarryKeyWeight.progressionFold),
   (`Aurora.Lift.SkewMosaicCfg.Stitch, `Aurora.Lift.SkewMosaicCfg.iterIsa_csimp,
    `Aurora.Lift.SkewMosaicCfg.iterIsa, `Aurora.Lift.SkewMosaicCfg.iterIsaFast),
   (`Aurora.Lift.SkewMosaicCfg, `Aurora.Lift.SkewMosaicCfg.walk_csimp,
    `Aurora.Lift.SkewMosaicCfg.walk, `Aurora.Lift.SkewMosaicCfg.walkFast),
   (`Aurora.Lift.SkewMosaicCfg, `Aurora.Lift.SkewMosaicCfg.synthesize_csimp,
    `Aurora.Lift.SkewMosaicCfg.synthesize, `Aurora.Lift.SkewMosaicCfg.synthesizeFast),
   (`Aurora.Proof.MBP, `Aurora.Proof.MBP.evalMleFast_csimp,
    `Aurora.Proof.MBP.evalMleFast, `Aurora.Proof.MBP.evalMleFastArray),
   (`Aurora.Target.AgaveAprofOpening, `Aurora.Exec.whirColumn_csimp,
    `Aurora.Exec.whirColumn, `Aurora.Exec.whirColumnFast),
   (`Aurora.Target.AgaveAprofOpening, `Aurora.Exec.whirHorner_csimp,
    `Aurora.Exec.whirHorner, `Aurora.Exec.whirHornerFast),
   (`Aurora.Target.EvmStackMount, `Aurora.Target.JauneEvm.StackMount.checkLayout_csimp,
    `Aurora.Target.JauneEvm.StackMount.checkLayout, `Aurora.Target.JauneEvm.StackMount.checkLayoutIndexed),
   (`Aurora.Mounts.JauneEvmMount.Runtime.StepAndFrame, `Aurora.Mounts.JauneEvmMount.isValidJumpDest_csimp,
    `Aurora.Mounts.JauneEvmMount.isValidJumpDest, `Aurora.Mounts.JauneEvmMount.isValidJumpDestLinear),
   (`Aul4.Translation.HoistedTlb, `Aul4.touchedVpns_csimp, `Aul4.touchedVpns, `Aul4.touchedVpnsFast),
   (`Aul4.Translation.HoistedTlb, `Aul4.execHoistedTlb_csimp,
    `Aul4.execHoistedTlb, `Aul4.execHoistedTlbIndexed),
   (`Aurora.Mounts.JauneEvmMount.Runtime.StepAndFrame, `Aurora.Mounts.JauneEvmMount.runCancunNoting_csimp,
    `Aurora.Mounts.JauneEvmMount.runCancunNoting, `Aurora.Mounts.JauneEvmMount.runCancunNotingFast),
   (`Aurora.Mounts.Rv64SailMount.PageTablesAndExec, `Aurora.Mounts.Rv64SailMount.rv64SailRun_csimp,
    `Aurora.Mounts.Rv64SailMount.rv64SailRun, `Aurora.Mounts.Rv64SailMount.rv64SailRunFast),
   (`Aurora.Mounts.Rv64SailMount.HoistedTlbAndWorkload, `Aurora.Mounts.Rv64SailMount.runRv64SailInstrs_csimp,
    `Aurora.Mounts.Rv64SailMount.runRv64SailInstrs, `Aurora.Mounts.Rv64SailMount.runRv64SailInstrsFast),
   (`Aurora.Mounts.JauneEvmMount.Runtime.StepAndFrame, `Aurora.Mounts.JauneEvmMount.runCancunFuel_csimp,
    `Aurora.Mounts.JauneEvmMount.runCancunFuel, `Aurora.Mounts.JauneEvmMount.runCancunFuelFast),
   (`Aurora.Mounts.JauneEvmMount.SkewBlockCfg.Meter, `Aurora.Mounts.JauneEvmMount.SkewBlockCfg.exec_csimp,
    `Aurora.Mounts.JauneEvmMount.SkewBlockCfg.exec, `Aurora.Mounts.JauneEvmMount.SkewBlockCfg.execFast),
   (`Aurora.Target.TwoStratumReceiver, `Aurora.Exec.evalVProgAlg_csimp,
    `Aurora.Target.Receiver.evalVProgAlg, `Aurora.Exec.evalVProgAlgFast),
   (`Aurora.Target.TwoStratumReceiver, `Aurora.Exec.evalVProg_csimp,
    `Aurora.Core.Syntax.evalVProg, `Aurora.Exec.evalVProgFast),
   (`Aurora.Target.AgaveRun, `Aurora.Target.ChainPackage.runVault_csimp,
    `Aurora.Target.ChainPackage.runVault, `Aurora.Target.ChainPackage.runVaultFast),
   (`Aurora.Proof.JaggedPcsReduction, `Aurora.Proof.JaggedPcsReduction.sparseClaim_csimp,
    `Aurora.Proof.JaggedPcsReduction.sparseClaim, `Aurora.Proof.JaggedPcsReduction.sparseClaimLive),
   (`Aurora.Exec.CircuitInstance, `Aurora.Exec.Circuit384.CircuitDynamicStatement.digest_eq_stream,
    `Aurora.Exec.Circuit384.CircuitDynamicStatement.digest, `Aurora.Exec.Circuit384.CircuitDynamicStatement.digestStream),
   (`Aurora.Exec.CircuitInstance, `Aurora.Exec.Circuit384.CircuitDynamicStatement.admitted_eq_stream,
    `Aurora.Exec.Circuit384.CircuitDynamicStatement.admitted, `Aurora.Exec.Circuit384.CircuitDynamicStatement.admittedStream),
   (`Aurora.Exec.CircuitLinear, `Aurora.Exec.Circuit384.linearColumn_csimp,
    `Aurora.Exec.Circuit384.linearColumn, `Aurora.Exec.Circuit384.linearColumnFast),
   (`Aurora.Exec.CircuitDynamic, `Aurora.Exec.Circuit384.finishProof_csimp,
    `Aurora.Exec.Circuit384.finishProof, `Aurora.Exec.Circuit384.finishProofFast),
   (`Aurora.Exec.CircuitDynamic, `Aurora.Exec.Circuit384.buildProof_csimp,
    `Aurora.Exec.Circuit384.buildProof, `Aurora.Exec.Circuit384.buildProofFast),
   (`Aurora.Exec.CircuitWire, `Aurora.Exec.Circuit384.verifyCircuitBytes384_csimp,
    `Aurora.Exec.Circuit384.verifyCircuitBytes384, `Aurora.Exec.Circuit384.verifyCircuitBytesShared),
   (`Aurora.Exec.WhirSumcheck, `Aurora.Exec.Scaled.Gruen.foldOracle_csimp,
    `Aurora.Exec.Scaled.Gruen.foldOracle, `Aurora.Exec.Scaled.Gruen.foldOracleDirect),
   (`Aurora.Exec.WhirSumcheck, `Aurora.Exec.Scaled.Sumcheck.replaySC_csimp,
    `Aurora.Exec.Scaled.Sumcheck.replaySC, `Aurora.Exec.Scaled.Sumcheck.replayBlock),
   (`Aurora.Proof.ArbitraryVkTreePcd, `Aurora.Proof.ArbitraryVkTreePcd.ProofTree.visit_eq,
    `Aurora.Proof.ArbitraryVkTreePcd.ProofTree.brecOn.go, `Aurora.Proof.ArbitraryVkTreePcd.ProofTree.visit),
   (`Aurora.Exec.JaggedOpening, `Aurora.Exec.JaggedOpening.productRounds_csimp,
    `Aurora.Exec.JaggedOpening.productRounds, `Aurora.Exec.JaggedOpening.productRoundsFast),
   (`Aurora.Exec.JaggedOpening, `Aurora.Exec.JaggedOpening.proveRounds_csimp,
    `Aurora.Exec.JaggedOpening.proveRounds, `Aurora.Exec.JaggedOpening.proveRoundsFast),
   (`Aurora.Exec.CircuitTranscript, `Aurora.Exec.Circuit384.sendRounds_csimp,
    `Aurora.Exec.Circuit384.sendRounds, `Aurora.Exec.Circuit384.sendRoundsFast),
   (`Aurora.Exec.WhirSumcheck, `Aurora.Exec.Scaled.Gruen.mle_csimp,
    `Aurora.Exec.Scaled.mle, `Aurora.Exec.Scaled.Gruen.sparseMle),
   (`Aurora.Exec.WhirSumcheck, `Aurora.Exec.Scaled.Sumcheck.runSCFolded_csimp,
    `Aurora.Exec.Scaled.Sumcheck.runSCFolded, `Aurora.Exec.Scaled.Sumcheck.runPrepared),
   (`Aurora.Exec.AdditiveEvalFast, `Aurora.Exec.FieldsSoA.Additive.Linear.transform_eq,
    `Aurora.Exec.FieldsSoA.Additive.transform, `Aurora.Exec.FieldsSoA.Additive.Linear.execute),
   (`Aurora.Exec.AdditiveEvalFast, `Aurora.Exec.FieldsSoA.Additive.Linear.eval_eq,
    `Aurora.Exec.FieldsSoA.Additive.eval, `Aurora.Exec.FieldsSoA.Additive.Linear.evalOwned),
   (`Aurora.Exec.AdditiveTaylor, `Aurora.Exec.FieldsSoA.Additive.taylor_eq_taylorList,
    `Aurora.Exec.FieldsSoA.Additive.taylor, `Aurora.Exec.FieldsSoA.Additive.taylorList),
   (`Aurora.Exec.AdditiveEvalFast, `Aurora.Exec.FieldsSoA.Additive.tabulate_eq,
    `Aurora.Exec.FieldsSoA.Additive.tabulate, `Aurora.Exec.Scaled.tabulate),
   (`Aurora.Exec.AdditiveEvalFast, `Aurora.Exec.FieldsSoA.Additive.Linear.blocks_eq,
    `Aurora.Exec.FieldsSoA.Additive.Linear.blocks, `Aurora.Exec.FieldsSoA.Additive.Linear.blocksOwned),
   (`Aurora.Exec.AdditiveEvalFast, `Aurora.Exec.FieldsSoA.Additive.Linear.monic_eq,
    `Aurora.Exec.FieldsSoA.Additive.Linear.monic, `Aurora.Exec.FieldsSoA.Additive.Linear.monicOwned),
   (`Aurora.Exec.AdditiveTaylor, `Aurora.Exec.FieldsSoA.Additive.convert_eq_convertOwned,
    `Aurora.Exec.FieldsSoA.Additive.convert, `Aurora.Exec.FieldsSoA.Additive.convertOwned),
   (`Aurora.Exec.AdditiveTaylor, `Aurora.Exec.FieldsSoA.Additive.encodeBuffer_eq_encodeOwned,
    `Aurora.Exec.FieldsSoA.Additive.encodeBuffer, `Aurora.Exec.FieldsSoA.Additive.encodeOwned),
   (`Aurora.Exec.FastNttAndFft, `Aurora.Exec.FieldsSoA.Radix2.fft_csimp,
    `Aurora.Exec.FieldsSoA.Radix2.fft, `Aurora.Exec.FieldsSoA.Radix2.fftOwned),
   (`Aurora.Exec.FastNttAndFft, `Aurora.Exec.FieldsSoA.Radix2.ifft_csimp,
    `Aurora.Exec.FieldsSoA.Radix2.ifft, `Aurora.Exec.FieldsSoA.Radix2.ifftOwned),
   (`Aurora.Exec.FastNttAndFft, `Aurora.Exec.FieldsSoA.fp61CyclicMulFast_csimp,
    `Aurora.Exec.FieldsSoA.fp61CyclicMulFast, `Aurora.Exec.FieldsSoA.fp61CyclicMulOwned),
   (`Aurora.Exec.FlatHeap384, `Aurora.Exec.buildFlatMerkle384_eq_owned,
    `Aurora.Exec.buildFlatMerkle384, `Aurora.Exec.buildFlatMerkle384Owned),
   (`Aurora.Exec.Steiner384, `Aurora.Exec.packSteiner384_eq_owned,
    `Aurora.Exec.packSteiner384, `Aurora.Exec.packSteiner384Owned),
   (`Aurora.Exec.Steiner384, `Aurora.Exec.verifySteiner384SinglePass_eq_owned,
    `Aurora.Exec.verifySteiner384SinglePass, `Aurora.Exec.verifySteiner384SinglePassOwned),
   (`Aurora.Exec.Steiner384, `Aurora.Exec.steiner384Calls_eq_owned,
    `Aurora.Exec.steiner384Calls, `Aurora.Exec.steiner384CallsOwned),
   (`Aurora.Proof.ZodaStateDiffDa, `Aurora.Proof.ZodaStateDiffDa.verifyCustody_eq_fast,
    `Aurora.Proof.ZodaStateDiffDa.verifyCustody, `Aurora.Proof.ZodaStateDiffDa.verifyCustodyFast),
   (`Aurora.Proof.ZodaStateDiffDa, `Aurora.Proof.ZodaStateDiffDa.checkCandidate_csimp,
    `Aurora.Proof.ZodaStateDiffDa.checkCandidate, `Aurora.Proof.ZodaStateDiffDa.checkCandidateFast),
   (`Aurora.Protocol.Agency.VeriFssDoram, `Aurora.Protocol.Agency.commitPath_csimp,
    `Aurora.Protocol.Agency.commitPath, `Aurora.Protocol.Agency.commitPathFast),
   (`Aurora.OS.Blender.Decomposition, `Aurora.OS.BlenderGrove.GroveIndex.visit_csimp,
    `Aurora.OS.BlenderGrove.GroveIndex.visit, `Aurora.OS.BlenderGrove.GroveIndex.visitFast),
   (`Aurora.OS.Blender.Decomposition, `Aurora.OS.BlenderGrove.GroveTerm.recompAt_csimp,
    `Aurora.OS.BlenderGrove.GroveTerm.recompAt, `Aurora.OS.BlenderGrove.GroveTerm.recompAtFast),
   (`Aurora.Exec.WhirOracle384, `Aurora.Exec.Scaled384.rowHashSalted_eq_stream,
    `Aurora.Exec.Scaled384.rowHashSalted, `Aurora.Exec.Scaled384.rowHashSaltedStream),
   (`Aurora.Exec.WhirOracle384, `Aurora.Exec.Scaled384.oracleSalted_eq_owned,
    `Aurora.Exec.Scaled384.oracleSalted, `Aurora.Exec.Scaled384.oracleSaltedOwned),
   (`Aurora.Exec.WhirEncode, `Aurora.Exec.Scaled.Lch.cosetPlan_eq,
    `Aurora.Exec.Scaled.Lch.cosetPlan, `Aurora.Exec.Scaled.Lch.upperPlan),
   (`Aurora.Exec.Clmul4, `Aurora.Exec.clmul64Fast_csimp,
    `Aurora.Exec.clmul64Fast, `Aurora.Exec.clmul64Word),
   (`Aurora.Mounts.VerifiedElfMount.Elf64Slicer, `Aurora.Mounts.VerifiedElfMount.baGet_csimp,
    `Aurora.Mounts.VerifiedElfMount.baGet?, `Aurora.Mounts.VerifiedElfMount.baIndex),
   (`Aurora.Prob.FinProb.Distributions, `Aurora.Prob.FinProb.SampleDist.probOf_csimp,
    `Aurora.Prob.FinProb.SampleDist.probOf, `Aurora.Prob.FinProb.SampleDist.probOfFast),
   (`Aurora.Prob.FinProb.Couplings, `Aurora.Prob.FinProb.SampleDist.mass_csimp,
    `Aurora.Prob.FinProb.SampleDist.mass, `Aurora.Prob.FinProb.SampleDist.massFast),
   (`Aurora.Prob.FinProb.Couplings, `Aurora.Prob.FinProb.SampleDist.period_csimp,
    `Aurora.Prob.FinProb.SampleDist.period, `Aurora.Prob.FinProb.SampleDist.periodFast),
   (`Aurora.Exec.CircuitExtraction, `Aurora.Exec.Circuit384.repairCoset_eq_repairCosetFast,
    `Aurora.Exec.Scaled384.repairCoset, `Aurora.Exec.Circuit384.repairCosetFast)]

def isTargetRoot (r : Name) : Bool :=
  r == `Aurora || r == `Aul4

def isTargetModule (m : Name) : Bool :=
  (isTargetRoot m || isTargetRoot m.getRoot) && m != `Aurora.LintMain && m != `Aurora.LintMain.Checks

def inOurs (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some idx =>
    if h : idx.toNat < env.header.moduleNames.size then
      isTargetModule env.header.moduleNames[idx.toNat]
    else false
  | none =>
    let user := privateToUserName name
    isTargetModule user

def dependencies (info : ConstantInfo) : Array Name :=
  let body := match info.value? (allowOpaque := true) with
    | some value => value.getUsedConstants
    | none => #[]
  let extra := match info with
    | .inductInfo v => v.ctors.toArray
    | .recInfo v => v.rules.toArray.flatMap (·.rhs.getUsedConstants)
    | _ => #[]
  -- foldConsts already visits each name once per expression. Deduplicate
  -- across the type, opaque body, constructors and recursor rule RHSs too.
  Id.run do
    let mut deps := info.type.getUsedConstants
    if body.isEmpty && extra.isEmpty then return deps
    let mut seen := NameSet.ofArray deps
    for dep in body ++ extra do
      unless seen.contains dep do
        seen := seen.insert dep
        deps := deps.push dep
    return deps

/-- Constants reachable from `roots`, each with its direct dependencies. -/
def reachable (env : Environment) (roots : Array Name) : Std.HashMap Name (Array Name) := Id.run do
  let mut graph : Std.HashMap Name (Array Name) := {}
  let mut stack := roots
  while h : stack.size > 0 do
    let name := stack[stack.size - 1]
    stack := stack.pop
    unless graph.contains name do
      let deps := (env.find? name).map dependencies |>.getD #[]
      graph := graph.insert name deps
      for dep in deps do
        unless graph.contains dep do stack := stack.push dep
  return graph

def reverseDependencies (graph : Std.HashMap Name (Array Name)) :
    Std.HashMap Name (Array Name) := Id.run do
  let mut users : Std.HashMap Name (Array Name) := {}
  for (name, deps) in graph do
    for dep in deps do
      users := users.alter dep fun old => some ((old.getD #[]).push name)
  return users

/-- Constants reaching a disallowed axiom or forbidden compiler-trust hook. -/
def tainted (env : Environment) (graph users : Std.HashMap Name (Array Name)) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut queue : Array Name := #[]
  for (name, _) in graph do
    let isBadAxiom := match env.find? name with
      | some (.axiomInfo _) => !allowedAxioms.contains name
      | _ => false
    if isBadAxiom || forbiddenTrustHooks.contains name then
      unless seen.contains name do
        seen := seen.insert name
        queue := queue.push name
  while h : queue.size > 0 do
    let name := queue[queue.size - 1]
    queue := queue.pop
    for user in users.getD name #[] do
      unless seen.contains user do
        seen := seen.insert user
        queue := queue.push user
  return seen

def forbiddenAxiomsOf (env : Environment) (graph : Std.HashMap Name (Array Name))
    (bad : NameSet) (root : Name) : Array Name := Id.run do
  let mut found : NameSet := {}
  let mut seen : NameSet := {}
  let mut stack := #[root]
  while h : stack.size > 0 do
    let name := stack[stack.size - 1]
    stack := stack.pop
    unless seen.contains name do
      seen := seen.insert name
      let isBadAxiom := match env.find? name with
        | some (.axiomInfo _) => !allowedAxioms.contains name
        | _ => false
      if isBadAxiom || forbiddenTrustHooks.contains name then
        found := found.insert name
      stack := stack ++ (graph.getD name #[]).filter bad.contains
  return found.toArray.qsort Name.lt

/-- Compiler-generated `X._unsafe_rec` helper for a safe recursive `defnInfo` `X` in the same module. -/
def isRecursionHelper (env : Environment) (name : Name) (info : ConstantInfo) : Bool :=
  match Compiler.isUnsafeRecName? name, info with
  | some base, .defnInfo v =>
    v.safety == .partial && env.getModuleIdxFor? base == env.getModuleIdxFor? name &&
      match env.find? base with
      | some (.defnInfo b) => b.safety == .safe
      | _ => false
  | _, _ => false

/-- A `partial def` is an opaque constant implemented by its recursion helper. -/
def isPartialDef (env : Environment) (name : Name) (info : ConstantInfo) : Bool :=
  info matches .opaqueInfo _ && env.contains (Compiler.mkUnsafeRecName name)

/-- Lean 4.37+ auto-generates `T.ctorIdx` with `@[implemented_by T.ctorIdx._impl]` for every
inductive type `T`. Accept `T.ctorIdx._impl` (and its `implemented_by` hook on `T.ctorIdx`)
strictly when `T` is an `.inductInfo` declared in the exact same module. -/
def isCtorIdxImpl (env : Environment) (name : Name) : Bool :=
  match name with
  | .str (.str indName "ctorIdx") "_impl" =>
    env.getModuleIdxFor? indName == env.getModuleIdxFor? name &&
      match env.find? indName with
      | some (.inductInfo _) => true
      | _ => false
  | _ => false

def isCtorIdxImplementedBy (env : Environment) (name impl : Name) : Bool :=
  match name with
  | .str _ "ctorIdx" =>
    impl == .str name "_impl" && isCtorIdxImpl env impl
  | _ => false

private def isEqNumSuffix (s : String) : Bool :=
  match s.toList with
  | 'e' :: 'q' :: '_' :: rest => !rest.isEmpty && rest.all Char.isDigit
  | _ => false

/-- Check whether `name` is a Lean compiler/elaborator auto-generated helper declaration.
Note: user theorems starting with `eq_` (e.g. `eq_of_abtEq`) and typeclass instances
(`instDecidableEq*`, `instRepr*`, `instBEq*`, `instInhabited*`) are NOT exempted, ensuring
Gate 2 and Gate 3 always audit them. -/
def isAutoGeneratedDecl (env : Environment) (name : Name) : Bool :=
  -- Lean realizes reserved congruence lemmas on demand, sometimes for
  -- imported constants such as Eq.mpr. Use the compiler's own name predicate
  -- and require the parent to exist, as in Lean.Meta.CongrTheorems.
  let generatedCongr := match name with
    | .str parent suffix => Lean.Meta.isCongrReservedNameSuffix suffix && env.contains parent
    | _ => false
  if generatedCongr || Lean.isAuxRecursor env name || Lean.Meta.isMatcherCore env name ||
      (Compiler.isUnsafeRecName? name).isSome || isCtorIdxImpl env name ||
      env.isProjectionFn name then
    true
  else
    let user := privateToUserName name
    let rec hasAutoComponent : Name → Bool
      | .anonymous => false
      | .num p _ => hasAutoComponent p
      | .str p s =>
        if s == "_sunfold" || s.startsWith "_sunfold" ||
           s.startsWith "_sizeOf_" || s.startsWith "match_" ||
           s.startsWith "_match_" || s.startsWith "_cstage" ||
           s.startsWith "_closed_" || s.startsWith "_boxed" ||
           s.startsWith "_rarg" || s.startsWith "_redArg" ||
           s.startsWith "_proof_" || s == "_unary" then
          true
        else
          hasAutoComponent p
    if hasAutoComponent user then
      true
    else
      match user with
      | .str _ s =>
        s == "rec" || s == "recOn" || s == "casesOn" || s == "brecOn" ||
        s == "below" || s == "ibelow" || s == "binductionOn" ||
        s == "ndrec" || s == "ndrecOn" || s == "drec" || s == "drecOn" ||
        s == "noConfusion" || s == "noConfusionType" ||
        s == "ctorIdx" || s == "ctorElim" || s == "ctorElimType" ||
        s == "inj" || s == "injEq" || s == "injArrow" ||
        s == "sizeOf_spec" || s == "ofNat" || s == "toCtorIdx" ||
        s == "eq_def" || s == "eq_unfold" || isEqNumSuffix s || s.startsWith "_eq_"
      | _ => false

/-- Peel `∀` binders, retaining the domain in the context of preceding binders. -/
def telescope (e : Expr) (acc : Array (BinderInfo × Expr) := #[]) :
    Array (BinderInfo × Expr) × Expr :=
  match e with
  | .mdata _ b => telescope b acc
  | .forallE _ t b bi => telescope b (acc.push (bi, t))
  | core => (acc, core)

def headConst (e : Expr) : Option Name := e.getAppFn'.constName?

/-- Check whether a proof term reduces syntactically to returning one of its outer lambda binders
verbatim (`fun x ... => x`) or wrapping it in a trivial projection/constructor (`x.1`, `x.2`,
`And.left`, `And.right`, `Prod.fst`, `Prod.snd`, `Or.inl`, `Or.inr`, `Eq.symm`). -/
def isDirectBinderProjection (e : Expr) : Bool :=
  let rec isBoundVar (depth : Nat) : Expr → Bool
    | .mdata _ inner => isBoundVar depth inner
    | .bvar idx => depth > 0 && idx < depth
    | _ => false
  let rec isTrivialWrapper (depth : Nat) : Expr → Bool
    | .mdata _ inner => isTrivialWrapper depth inner
    | .bvar idx => depth > 0 && idx < depth
    | .proj _ _ inner => isBoundVar depth inner
    | app@(.app _ _) =>
      let fn := app.getAppFn
      let args := app.getAppArgs
      if fn.isConstOf ``And.left || fn.isConstOf ``And.right ||
         fn.isConstOf ``Prod.fst || fn.isConstOf ``Prod.snd ||
         fn.isConstOf ``Or.inl || fn.isConstOf ``Or.inr ||
         fn.isConstOf ``Eq.symm then
        match args.back? with
        | some lastArg => isBoundVar depth lastArg
        | none => false
      else
        false
    | _ => false
  let rec go (depth : Nat) : Expr → Bool
    | .mdata _ inner => go depth inner
    | .lam _ _ body _ => go (depth + 1) body
    | body => isTrivialWrapper depth body
  go 0 e

/-- Check all conjuncts, with no depth cutoff. -/
def hasTrueConjunct : Expr → Bool
  | .mdata _ e => hasTrueConjunct e
  | .app (.app f a) b =>
    f.consumeMData.isConstOf ``And && (hasTrueConjunct a || hasTrueConjunct b)
  | e => e.isConstOf ``True

def hasAndIntroTrueIntro : Expr → Bool
  | .mdata _ e => hasAndIntroTrueIntro e
  | .app (.app f a) b =>
    f.getAppFn'.isConstOf ``And.intro && (hasAndIntroTrueIntro a || hasAndIntroTrueIntro b)
  | e => e.isConstOf ``True.intro

/-- Check whether a premise type is trivially uninhabited (`False`, `Empty`, `PEmpty`,
`false = true`, or `true = false`). -/
def isTriviallyFalsePremise (ty : Expr) : Bool :=
  let core := Expr.consumeMData ty
  let hd := core.getAppFn
  if hd.isConstOf ``False || hd.isConstOf ``Empty || hd.isConstOf ``PEmpty then
    true
  else if hd.isConstOf ``Eq then
    let args := core.getAppArgs
    match args[1]?, args[2]? with
    | some lhs, some rhs =>
      let l := Expr.consumeMData lhs
      let r := Expr.consumeMData rhs
      (l.isConstOf ``Bool.false && r.isConstOf ``Bool.true) ||
      (l.isConstOf ``Bool.true && r.isConstOf ``Bool.false)
    | _, _ => false
  else
    false

/-- A constant whose own type ends in `Prop`: something that can be assumed as a hypothesis. -/
def isPredicate (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some info => ((telescope info.type).2).isProp
  | none => false

/-- Does the proof use the final argument of its explicit lambda telescope?
A certificate in Type can itself be refuted, just like a proposition. -/
private def usesFinalArgument : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e =>
    match Expr.consumeMData e with
    | .lam _ _ body _ => if n == 0 then body.hasLooseBVar 0 else usesFinalArgument n body
    | _ => false

/-- Check whether a public theorem genuinely references at least one `Aurora.*`/`Aul4.*` constant:
either in `concl` directly, OR in a binder `i` whose de Bruijn index is actually referenced in a
later binder or `concl`, OR in a `Prop` hypothesis constraining an earlier variable `k < i` that
appears in `concl` (or in the negated hypothesis of a `P → False` theorem).
Blocks dummy unused `(_ : FIPGrade) : 256 - 205 < 128` anti-sticker bypasses. -/
def referencesOursMeaningfully (env : Environment) (isOurs : Name → Bool)
    (binders : Array (BinderInfo × Expr)) (concl : Expr) (proof : Option Expr) : Bool := Id.run do
  if concl.getUsedConstants.any isOurs then
    return true
  let n := binders.size
  let conclIsFalse := (Expr.consumeMData concl).getAppFn.isConstOf ``False
  for h : i in [0:n] do
    let (_, bTy) := binders[i]
    if bTy.getUsedConstants.any isOurs then
      if concl.hasLooseBVar (n - 1 - i) then
        return true
      let mut usedLater := false
      for h2 : j in [i + 1 : n] do
        if (binders[j].2).hasLooseBVar (j - 1 - i) then
          usedLater := true
      if usedLater then
        return true
      -- For a negative certificate theorem require the project type itself
      -- as the final domain and verify that the proof consumes that binder.
      if conclIsFalse && i + 1 == n && (headConst bTy).any isOurs &&
          proof.any (usesFinalArgument n) then
        return true
      let isPropHyp := (headConst (telescope bTy).2).map (isPredicate env) |>.getD false
      if isPropHyp then
        if conclIsFalse && i + 1 == n then
          return true
        for k in [0:i] do
          if bTy.hasLooseBVar (i - 1 - k) && concl.hasLooseBVar (n - 1 - k) then
            return true
  return false

/-- Strip outer lambdas and `let` bindings (up to `fuel` steps). -/
def stripOuterBinders : Nat → Expr → Expr
  | 0, cur => Expr.consumeMData cur
  | fuel + 1, cur =>
    match Expr.consumeMData cur with
    | .lam _ _ body _ => stripOuterBinders fuel body
    | .letE _ _ val body _ => stripOuterBinders fuel (body.instantiate1 val)
    | core => core

/-- Collect `Aurora.*`/`Aul4.*` `Prop` predicate heads assumed in a premise, recursing through `And`. -/
def collectPremisePreds (env : Environment) (isOurs : Name → Bool)
    (e : Expr) : Nat → Array Name
  | 0 => #[]
  | fuel + 1 =>
    let core := Expr.consumeMData (telescope e).2
    match headConst core with
    | some ``And =>
      let args := core.getAppArgs
      (args[0]?.map (collectPremisePreds env isOurs · fuel) |>.getD #[]) ++
      (args[1]?.map (collectPremisePreds env isOurs · fuel) |>.getD #[])
    | some h =>
      if isOurs h && isPredicate env h then #[h] else #[]
    | none => #[]

/-- Detect `Fact`-named wrapper classes used to smuggle arbitrary `Prop` assumptions via `[...]`. -/
def isFactHead (e : Expr) : Bool :=
  match headConst e with
  | some (.str _ "Fact") => true
  | _ => false

/-- Reverse breadth-first search retains the next hop on a shortest dependency
path to Classical.choice. Type and body edges include private definitions and
the source of an opaque proposition. No axiom is inferred from a name match. -/
def choicePaths (users : Std.HashMap Name (Array Name)) : Std.HashMap Name Name := Id.run do
  let mut paths : Std.HashMap Name Name := {}
  let mut queue := #[``Classical.choice]
  let mut i := 0
  while h : i < queue.size do
    let dep := queue[i]
    for user in users.getD dep #[] do
      unless paths.contains user do
        paths := paths.insert user dep
        queue := queue.push user
    i := i + 1
  return paths

private def renderPath (paths : Std.HashMap Name Name) (root : Name) : String := Id.run do
  let mut path := #[root]
  let mut cur := root
  while let some dep := paths[cur]? do
    path := path.push dep
    cur := dep
  return String.intercalate " → " (path.toList.map (toString ∘ privateToUserName))

/-- Strict roots are the exported declarations in each requested module, or
the declarations of a requested namespace across the loaded modules. Following
an edge across a module or visibility boundary never ends a dependency path. -/
def auditChoice (env : Environment) (graph : Std.HashMap Name (Array Name))
    (paths : Std.HashMap Name Name) (roots : Array Name) (ns : Option Name) :
    Nat × Array String := Id.run do
  let mut checked := 0
  let mut errors := #[]
  for (n, _) in graph do
    if isPrivateName n then continue
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    let wanted := match ns with
      | some name => isTargetModule m && name.isPrefixOf n
      | none => roots.contains m
    unless wanted do continue
    checked := checked + 1
    if paths.contains n then
      errors := errors.push s!"Classical.choice in {m}: {renderPath paths n}"
  if checked == 0 then
    errors := errors.push "no exported declarations matched the no-choice selection"
  return (checked, errors)

/-- Pin each executable by full name. The module selects the scope where
its absence must also be reported, even if implementation shards move. -/
def executableRoots : Array (Name × Name) :=
  #[ (`Aurora.Core.Syntax, `Aurora.Core.Syntax.evalSem),
     (`Aurora.Meta.StageAffine, `Aurora.Meta.Stage.stageToCoreTerm),
     (`Aurora.Core.JudgeSpec.ConvTape, `Aurora.Core.Judge.checkConvTape),
     (`Aurora.MicroKernel.AuroracMicro, `Aurora.MicroKernel.AuroracMicro.verifyAurmBundle),
     (`Aurora.Core.HypergraphStackEval, `Aurora.Core.HypergraphStackEval.evalBoxedSubNet) ]

/-- Includes erased proofs and types. A deleted, renamed or hidden root
must fail the audit, even if no other declaration references it. -/
def auditExecutables (env : Environment) (roots : Array Name)
    (paths : Std.HashMap Name Name) : Array String := Id.run do
  let mut errors := #[]
  for n in roots do
    unless env.find? n matches some (.defnInfo _) do
      errors := errors.push s!"missing executable definition: {n}"
    if paths.contains n then
      errors := errors.push s!"Classical.choice in executable: {renderPath paths n}"
  return errors

def manifestRoots (env : Environment) (wholeProject : Bool) : Array Name :=
  executableRoots.filterMap fun (m, n) =>
    if wholeProject || env.header.moduleNames.contains m || env.contains n then some n else none

/-! ## Statement shapes

Checks on what a theorem says rather than on how it was proved. The premise probes, the
proof-record check and the closed-fixture check follow lean-audit v0.6 (`spec.vacuous_cone`,
`spec.domain_collapse`, `spec.identity`, `spec.record_hypothesis`, `spec.closed_seed`); the
input-ignoring-definition checks and the premise gate are new. -/

namespace Shape
open Meta

structure Opts where
  /-- Require joint evidence for every theorem with two or more project-predicate premises. -/
  strictTelescopes : Bool := false
  /-- Try to refute premises with `grind`. -/
  refute : Bool := true
  /-- Raw heartbeats per probe: one thousandth of this in `maxHeartbeats` units. -/
  refuteHeartbeats : Nat := 1000000
  jobs : Nat := 1
  /-- List `*witness*` theorems the premise gate no longer needs. -/
  witnessReport : Bool := false
  /-- Write the findings, per declaration, for the documentation map. -/
  jsonOut : Option String := none
  /-- Report functions whose theorems only observe size, tag or emptiness. -/
  coverage : Bool := false

/-- A project `Prop`-valued definition that is not recursive: safe to unfold when comparing
statements. -/
def isPlainPredicate (env : Environment) (isOurs : Name → Bool) (c : Name) : Bool :=
  isOurs c && !Meta.recExt.isTagged env c &&
    match env.find? c with
    | some (.defnInfo d) => d.type.getForallBody.isProp
    | _ => false

/-- Unfold plain project predicates, a few layers deep. -/
def expandPreds (env : Environment) (isOurs : Name → Bool) (e : Expr) (depth : Nat := 3) : Expr :=
  Id.run do
    let mut result := e
    for _ in [0:depth] do
      let next := result.replace fun a =>
        match a.getAppFn with
        | .const c ls =>
          if isPlainPredicate env isOurs c then
            match env.find? c with
            | some (.defnInfo d) =>
              if d.levelParams.length == ls.length then
                some ((d.value.instantiateLevelParams d.levelParams ls).beta a.getAppArgs)
              else none
            | _ => none
          else none
        | _ => none
      if next == result then break
      result := next
    return result

private partial def splitAnd (e : Expr) : List Expr :=
  let c := e.consumeMData
  if c.isAppOfArity ``And 2 then splitAnd (c.getArg! 0) ++ splitAnd (c.getArg! 1) else [c]

/-! ### Tactic probes -/

/-- Roll back messages, assignments, caches and declarations between experiments. -/
def isolated {α : Type} (x : MetaM α) : MetaM α := do
  let m ← get
  let s ← getThe Core.State
  try x finally
    set m
    set s

def bounded {α : Type} (limit : Nat) (x : MetaM α) : MetaM α :=
  withCurrHeartbeats <|
    withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := limit }) x

-- The kernel's interruption counter is thread-local and cumulative, so each check gets a thread.
@[noinline] private def checkOnce {α : Type} (work : Unit → Except Kernel.Exception α) :
    BaseIO (Except Kernel.Exception α) := do
  return work ()

private def kernelCheck {α : Type} (work : Unit → Except Kernel.Exception α) :
    BaseIO (Except Kernel.Exception α) := do
  let task ← BaseIO.asTask (checkOnce work) .dedicated
  return task.get

private def validated (type proof : Expr) (limit : Nat) : MetaM Bool := do
  if proof.hasMVar || proof.hasSorry || proof.hasFVar then return false
  let name ← mkFreshUserName `lintProbe
  let levelParams := (collectLevelParams (collectLevelParams {} type) proof).params.toList
  let k := (← getEnv).toKernelEnv
  let decl := Declaration.thmDecl { name, levelParams, type, value := proof }
  return (← kernelCheck fun _ => k.addDeclCore limit.toUSize 0 decl none).isOk

/-- A tactic closing the goal is not enough: the closed proof term is re-checked by the kernel
against the original statement. -/
def prove? (type : Expr) (tac : TSyntax `tactic) (limit : Nat) (expanded : Expr) :
    MetaM (Except String (Option Expr)) := isolated <| withLCtx {} {} do
  tryCatchRuntimeEx (do
    bounded limit do
      let goal ← mkFreshExprMVar expanded
      let (pending, _) ← Elab.runTactic goal.mvarId! tac
      if !pending.isEmpty then return .ok none
      let p ← instantiateMVars goal
      if ← validated type p (limit * 4) then return .ok (some p)
      return .error "tactic proof rejected by the kernel")
    (fun e => do return .error (← e.toMessageData.toString))

private def literalEmpty (x size : Expr) (p : Expr) : Bool := Id.run do
  let some (_, a, b) := p.eq? | return false
  for (u, v) in [(a, b), (b, a)] do
    if u != x && u != size then continue
    if v.rawNatLit? == some 0 || (v.isAppOfArity ``OfNat.ofNat 3 &&
        (v.getArg! 1).rawNatLit? == some 0) || v == mkStrLit "" ||
        [``List.nil, ``ByteArray.empty, ``Array.empty, ``EmptyCollection.emptyCollection].contains
          (v.getAppFn.constName?.getD .anonymous) then return true
    if v.isAppOf ``List.toArray && v.appArg!.isAppOf ``List.nil then return true
  return false

private def measureOf? (x t : Expr) : MetaM (Option Expr) := do
  match t.getAppFn.constName? with
  | some ``ByteArray => return some (mkApp (mkConst ``ByteArray.size) x)
  | some ``Array => return some (← mkAppM ``Array.size #[x])
  | some ``String => return some (← mkAppM ``String.length #[x])
  | some ``List => return some (← mkAppM ``List.length #[x])
  | _ => return none

/-- `spec.vacuous_cone` and `spec.domain_collapse`: the premises are contradictory, or leave only
the empty collection. A theorem that concludes `False` is exempt: there the contradiction is the
content. Scalars are not probed for collapse; `n ≤ 0` is an ordinary hypothesis. -/
def premiseProbe (env : Environment) (isOurs : Name → Bool) (d : TheoremVal) (limit : Nat)
    (log : IO.Ref (Std.HashMap String Nat)) : MetaM (Array String) :=
  forallTelescope d.type fun xs goal => do
    let disp := privateToUserName d.name
    if goal.consumeMData.isConstOf ``False then return #[]
    let mut ps : Array Expr := #[]
    for x in xs do
      let ld ← x.fvarId!.getDecl
      if !ld.binderInfo.isInstImplicit && (← isProp ld.type) then ps := ps.push ld.type
    if ps.isEmpty then return #[]
    let probe := fun (target : Expr) => do
      let t ← mkForallFVars xs target
      match ← prove? t (← `(tactic| grind)) limit (expandPreds env isOurs t) with
      | .ok r =>
        log.modify fun m => m.insert "attempted" (m.getD "attempted" 0 + 1)
        return r.isSome
      | .error msg =>
        let key := "failed: " ++ ((msg.splitOn "\n").headD msg).take 90
        log.modify fun m => m.insert key (m.getD key 0 + 1)
        return false
    if ← probe (mkConst ``False) then
      return #[s!"shape[vacuous-premises]: theorem {disp}: its premises are jointly contradictory"]
    let mut out := #[]
    for x in xs do
      let ld ← x.fvarId!.getDecl
      unless ps.any (·.containsFVar x.fvarId!) do continue
      let some size ← measureOf? x ld.type | continue
      if ps.any (fun p => literalEmpty x size p || literalEmpty x size (expandPreds env isOurs p)) then
        continue
      let some target ← observing? (do mkEq size (← mkNumeral (← inferType size) 0)) | continue
      if ← probe target then
        out := out.push <|
          s!"shape[domain-collapse]: theorem {disp}: its premises force {(← ppExpr target).pretty}"
    return out

/-! ### Conclusions that restate what the theorem was handed -/

/-- What a term hands its holder: its own proposition, its conjuncts, and the fields of a record,
proofs included. -/
private partial def atomsOf (env : Environment) (tm : Expr) (label : String) (fuel : Nat) :
    MetaM (Array (Expr × String)) := do
  if fuel == 0 then return #[]
  let ty ← instantiateMVars (← inferType tm)
  let tyR ← whnfR ty
  let mut out : Array (Expr × String) := #[]
  if ← isProp ty then out := out.push (ty, label)
  if tyR.isAppOfArity ``And 2 then
    out := out ++ (← atomsOf env (← mkAppM ``And.left #[tm]) label (fuel - 1))
    out := out ++ (← atomsOf env (← mkAppM ``And.right #[tm]) label (fuel - 1))
  else if let some s := tyR.getAppFn.constName? then
    if (getStructureInfo? env s).isSome && !isClass env s then
      for f in getStructureFields env s do
        let some p ← observing? (mkProjection tm f) | continue
        out := out ++ (← atomsOf env p s!"field `{f}` of {label}" (fuel - 1))
  return out

/-- The conclusion is the atom itself up to unfolding project predicates, or, as written, an
instance of a quantified atom that has no propositional hypotheses of its own. A law about a
defined notion (`le a a` from `join a a = a`) needs both an unfolding and an instantiation and is
not a restatement. -/
private def restates (env : Environment) (isOurs : Name → Bool) (atom goal : Expr) :
    MetaM Bool := do
  if atom == goal then return true
  let a := expandPreds env isOurs atom
  let g := expandPreds env isOurs goal
  if a == g then return true
  if atom.isForall then
    withoutModifyingState do
      let (ms, _, body) ← forallMetaTelescope atom
      for m in ms do
        if ← isProp (← inferType m) then return false
      withReducible <| isDefEqGuarded body goal
  else if a.isForall || g.isForall then
    return false
  else
    withoutModifyingState <| withReducible <| isDefEqGuarded a g

/-- `spec.identity`, extended to record fields: every conjunct of the conclusion is a premise, a
conjunct of one, or a field of a record the theorem takes. -/
def restatesPremise (env : Environment) (isOurs : Name → Bool) (d : TheoremVal) :
    MetaM (Option String) :=
  forallTelescope d.type fun xs goal => do
    let goalConjs := splitAnd goal
    if goalConjs.any (fun c => c.isConstOf ``False || c.isConstOf ``True) then return none
    let mut atoms : Array (Expr × String) := #[]
    for x in xs do
      let ld ← x.fvarId!.getDecl
      if ld.binderInfo.isInstImplicit then continue
      atoms := atoms ++ (← atomsOf env x s!"`{ld.userName}`" 3)
    if atoms.isEmpty || atoms.size > 96 then return none
    let mut labels : Array String := #[]
    for c in goalConjs do
      let mut hit : Option String := none
      for (a, label) in atoms do
        if ← restates env isOurs a c then
          hit := some label
          break
      match hit with
      | some l => labels := labels.push l
      | none => return none
    return some (", ".intercalate labels.toList)

/-! ### Definitions that ignore their input -/

structure DefShape where
  /-- Per leading argument of the value: a data argument (not a type, proof or instance). -/
  data : Array Bool
  fvars : Array FVarId
  types : Array Expr
  body : Expr
  /-- The value binds every argument its type takes. -/
  full : Bool

def defShape (d : DefinitionVal) : MetaM DefShape :=
  lambdaTelescope d.value fun xs body => do
    let mut data : Array Bool := #[]
    let mut types : Array Expr := #[]
    for x in xs do
      let ld ← x.fvarId!.getDecl
      let isData := !ld.binderInfo.isInstImplicit && !(← isProp ld.type) && !(← isTypeFormer x)
      data := data.push isData
      types := types.push ld.type
    return { data, fvars := xs.map (·.fvarId!), types, body,
             full := xs.size == (telescope d.type).1.size }

private partial def liveInM (dead : Std.HashMap Name (Array Bool)) (x : FVarId) (e : Expr) :
    StateM (Std.HashSet Expr) Bool := do
  if !e.hasFVar then return false
  if (← get).contains e then return false
  let r ← match e with
    | .fvar y => pure (x == y)
    | .app .. => do
      let fn := e.getAppFn
      let args := e.getAppArgs
      let flags := match fn with
        | .const c _ => dead.getD c #[]
        | _ => #[]
      let mut live ← liveInM dead x fn
      for h : i in [0:args.size] do
        if live then break
        unless flags.getD i false do
          live ← liveInM dead x args[i]
      pure live
    | .lam _ t b _ | .forallE _ t b _ => do
      if ← liveInM dead x t then pure true else liveInM dead x b
    | .letE _ t v b _ => do
      if ← liveInM dead x t then pure true
      else if ← liveInM dead x v then pure true
      else liveInM dead x b
    | .mdata _ b | .proj _ _ b => liveInM dead x b
    | _ => pure false
  unless r do modify (·.insert e)
  return r

/-- Does `x` occur anywhere other than in argument positions the callee ignores? -/
def liveIn (dead : Std.HashMap Name (Array Bool)) (x : FVarId) (e : Expr) : Bool :=
  (liveInM dead x e).run' {}

/-- Least fixed point: an argument is dead when the body never uses it except to pass it to an
argument that is already known dead. Structural recursion and pattern matching count as uses. -/
def deadTable (shapes : Std.HashMap Name DefShape) : Std.HashMap Name (Array Bool) := Id.run do
  let mut dead : Std.HashMap Name (Array Bool) := {}
  for (n, s) in shapes do
    dead := dead.insert n (Array.replicate s.data.size false)
  for _ in [0:6] do
    let mut changed := false
    for (n, s) in shapes do
      let cur := dead.getD n #[]
      let mut next := cur
      for h : i in [0:s.fvars.size] do
        if cur.getD i false || !(s.data.getD i false) then continue
        let x := s.fvars[i]
        let inTypes := (s.types.extract (i + 1) s.types.size).any (·.containsFVar x)
        if !inTypes && !liveIn dead x s.body then
          next := next.set! i true
          changed := true
      dead := dead.insert n next
    if !changed then break
  return dead

/-- Every data argument is dead, and there is at least one. -/
def isConstantFn (s : DefShape) (dead : Array Bool) : Bool :=
  s.full && s.data.any id &&
    (List.range s.data.size).all fun i => !(s.data.getD i false) || dead.getD i false

private partial def triviallyTrue (e : Expr) : Bool :=
  let c := e.consumeMData
  if c.isConstOf ``True then true
  else if c.isAppOfArity ``And 2 then triviallyTrue (c.getArg! 0) && triviallyTrue (c.getArg! 1)
  else if c.isAppOfArity ``Eq 3 then c.getArg! 1 == c.getArg! 2
  else if c.isAppOfArity ``Iff 2 then c.getArg! 0 == c.getArg! 1
  else if c.isAppOfArity ``HEq 4 then c.getArg! 1 == c.getArg! 3
  else match c with
    | .forallE _ _ b _ => triviallyTrue b
    | _ => false

/-- The two sides of each relation a conclusion asserts, through `∧` and `∃`. -/
private partial def relationSides (e : Expr) : List (Expr × Expr) :=
  let c := e.consumeMData
  if c.isAppOfArity ``And 2 then relationSides (c.getArg! 0) ++ relationSides (c.getArg! 1)
  else if c.isAppOfArity ``Exists 2 then
    match (c.getArg! 1).consumeMData with
    | .lam _ _ b _ => relationSides b
    | _ => []
  else if c.isAppOfArity ``Eq 3 || c.isAppOfArity ``Ne 3 then [(c.getArg! 1, c.getArg! 2)]
  else if c.isAppOfArity ``Iff 2 then [(c.getArg! 0, c.getArg! 1)]
  else if c.isAppOfArity ``HEq 4 then [(c.getArg! 1, c.getArg! 3)]
  else if [``LE.le, ``LT.lt, ``GE.ge, ``GT.gt].any (c.isAppOfArity · 4) then
    [(c.getArg! 2, c.getArg! 3)]
  else []

/-- A theorem none of whose inputs its statement can see, a relation between two terms that both
ignore the variable they share, or a comparison whose side is a function returning the same
value for every input. A dead parameter kept for a shared signature is not reported on its own:
the other inputs of such a theorem are live. -/
def ignoredInputs (dead : Std.HashMap Name (Array Bool)) (constFns : NameSet) (d : TheoremVal) :
    MetaM (Array String) :=
  forallTelescope d.type fun xs goal => do
    let disp := privateToUserName d.name
    let mut types : Array Expr := #[]
    for x in xs do
      types := types.push (← x.fvarId!.getDecl).type
    let stmt := types.push goal
    let sides := relationSides goal
    let mut out : Array String := #[]
    let mut occurring := 0
    let mut deadVars : Array (FVarId × Name) := #[]
    for h : i in [0:xs.size] do
      let x := xs[i]
      let ld ← x.fvarId!.getDecl
      if ld.binderInfo.isInstImplicit || (← isProp ld.type) || (← isTypeFormer x) then continue
      let later := stmt.extract (i + 1) stmt.size
      unless later.any (·.containsFVar x.fvarId!) do continue
      occurring := occurring + 1
      unless later.any (liveIn dead x.fvarId!) do
        deadVars := deadVars.push (x.fvarId!, ld.userName)
    let calleeOf := fun (x : FVarId) => stmt.findSome? fun t => (t.find? fun a =>
      a.isApp && (match a.getAppFn with
        | .const c _ =>
          let flags := dead.getD c #[]
          let args := a.getAppArgs
          (List.range args.size).any fun j =>
            flags.getD j false && (args.getD j default).containsFVar x
        | _ => false)).bind (·.getAppFn.constName?)
    let via := fun (x : FVarId) => match calleeOf x with
      | some c => s!"; `{privateToUserName c}` ignores it"
      | none => ""
    if occurring > 0 && deadVars.size == occurring then
      let names := ", ".intercalate (deadVars.toList.map fun (_, n) => s!"`{n}`")
      out := out.push <|
        s!"shape[dead-quantifier]: theorem {disp} quantifies over {names} and its statement depends on none of them{via deadVars[0]!.1}"
    else
      for (x, n) in deadVars do
        if sides.any fun (l, r) => l.containsFVar x && r.containsFVar x then
          out := out.push <|
            s!"shape[dead-quantifier]: theorem {disp} relates two terms that both ignore `{n}`{via x}"
    let mut seen : NameSet := {}
    for (l, r) in sides do
      for side in [l, r] do
        let some c := side.consumeMData.getAppFn.constName? | continue
        if constFns.contains c && side.getAppArgs.any (·.hasFVar) && !seen.contains c then
          seen := seen.insert c
          out := out.push <|
            s!"shape[constant-function]: theorem {disp} compares `{privateToUserName c}`, which returns the same value for every input"
    return out

/-! ### Closed fixtures under universal names -/

def universalClaimWords : List String :=
  ["sound", "soundness", "complete", "completeness", "correct", "correctness", "preserves",
   "preserved", "preservation", "refines", "refinement", "equiv", "equivalent", "equivalence",
   "noninterference", "secure", "security", "safe", "safety", "forever", "invariant", "binding",
   "hiding"]

def fixtureWords : List String :=
  ["example", "fixture", "kat", "sample", "test", "demo", "witness", "vector", "smoke",
   "regression", "instance", "closed", "concrete", "literal", "golden"]

private def containsWord (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

/-- `spec.closed_seed`, narrowed to the case that misleads: the name carries a universal claim
and names a function, and the statement only runs that function on closed inputs. A closed fact
about a named constant, and a predicate that quantifies inside its definition, are not fixtures.
A name or namespace that says it is a fixture is taken at its word. -/
def isClosedFixtureUnderUniversalName (env : Environment) (isOurs : Name → Bool) (name : Name)
    (type : Expr) : Bool := Id.run do
  let user := privateToUserName name
  let last := match user with
    | .str _ s => s.toLower
    | _ => ""
  let whole := (toString user).toLower
  unless (telescope type).1.isEmpty do return false
  unless (last.splitOn "_").any universalClaimWords.contains do return false
  if fixtureWords.any (containsWord whole) then return false
  let stmt := expandPreds env isOurs type
  if (stmt.find? fun e => e.isForall || e.isLambda).isSome then return false
  let consts := stmt.getUsedConstants.filter isOurs
  -- A predicate the lint cannot open may quantify inside.
  if consts.any (isPredicate env) then return false
  return consts.any fun c =>
    (match env.find? c with
      | some (.defnInfo d) => !(telescope d.type).1.isEmpty
      | _ => false) &&
    (match privateToUserName c with
      | .str _ s => s.length ≥ 3 && containsWord last s.toLower
      | _ => false)

/-! ### Proof-carrying records nobody builds -/

private def takesRecord (type : Expr) (s : Name) : Bool := Id.run do
  let mut t := type
  while true do
    match t.consumeMData with
    | .forallE _ dom body _ =>
      if dom.consumeMData.isAppOf s then return true
      t := body
    | _ => break
  return false

private def carriesProofs (env : Environment) (s : Name) : MetaM Bool := do
  let some sinfo := getStructureInfo? env s | return false
  if isClass env s || !inOurs env s || isPredicate env s then return false
  for f in sinfo.fieldInfo do
    let some proj := env.find? f.projFn | continue
    -- Quantifying the parameters and the receiver keeps a propositional field propositional.
    if ← isProp proj.type then return true
  return false

/-- `spec.record_hypothesis`: a theorem takes a record with a proof field, and nothing in the
tree builds that record without being handed one. -/
def recordHypotheses (env : Environment) (decls : Array (Name × ConstantInfo)) :
    MetaM (Array (Name × String)) := do
  let mut uses : Array (Name × Name) := #[]
  let mut targets : NameSet := {}
  let mut checked : Std.HashMap Name Bool := {}
  for (name, info) in decls do
    unless info matches .thmInfo _ && !isAutoGeneratedDecl env name do continue
    -- A refutation of the record is not a claim that rests on it.
    if (telescope info.type).2.consumeMData.isConstOf ``False then continue
    for (bi, dom) in (telescope info.type).1 do
      if bi == .instImplicit then continue
      let some s := dom.consumeMData.getAppFn.constName? | continue
      let relevant ← match checked[s]? with
        | some b => pure b
        | none => carriesProofs env s
      checked := checked.insert s relevant
      if relevant then
        uses := uses.push (name, s)
        targets := targets.insert s
  if targets.isEmpty then return #[]
  let mut ctors : Std.HashMap Name Name := {}
  for s in targets do
    if let some (.inductInfo i) := env.find? s then
      for c in i.ctors do ctors := ctors.insert c s
  let mut missing := targets
  for (name, info) in decls do
    if isAutoGeneratedDecl env name then continue
    if info matches .ctorInfo _ then continue
    let consts := info.type.getUsedConstants ++
      ((info.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[])
    if let some s := (telescope info.type).2.getAppFn.constName? then
      if missing.contains s && !takesRecord info.type s then missing := missing.erase s
    for c in consts do
      let some s := ctors[c]? | continue
      if missing.contains s && !takesRecord info.type s then missing := missing.erase s
  let mut out := #[]
  for (t, s) in uses do
    if missing.contains s then
      out := out.push <| Prod.mk t <|
        s!"shape[record-hypothesis]: theorem {privateToUserName t} takes `{s}`, which carries proofs and is never built without being assumed"
  return out

/-! ### The premise gate: producers and discharging consumers -/

private def isTrivialCarrier (e : Expr) : Bool :=
  let c := e.consumeMData
  c.isConstOf ``Unit || c.isConstOf ``PUnit || c.isConstOf ``Empty || c.isConstOf ``PEmpty

private def isTrivialValue (e : Expr) : Bool :=
  let c := e.consumeMData
  let hd := c.getAppFn
  hd.isConstOf ``Unit.unit || hd.isConstOf ``PUnit.unit || hd.isConstOf ``List.nil ||
  hd.isConstOf ``Array.empty || hd.isConstOf ``Array.mkEmpty || hd.isConstOf ``ByteArray.empty ||
  hd.isConstOf ``EmptyCollection.emptyCollection ||
  (hd.isConstOf ``List.toArray &&
    (c.getAppArgs.back?.any fun a => a.consumeMData.getAppFn.isConstOf ``List.nil)) ||
  c == mkStrLit ""

/-- `p a₁ … aₙ` says nothing when its type arguments are all `Unit` or `Empty`, or, for a
predicate with no type arguments, when every value argument is the unit or an empty collection.
One `Unit` parameter among real ones (an observation type, say) does not make an instance
trivial. -/
def isTrivialInstance (env : Environment) (fact : Expr) : Bool := Id.run do
  let fact := fact.consumeMData
  let some p := headConst fact | return false
  let some info := env.find? p | return false
  let doms := (telescope info.type).1
  let args := fact.getAppArgs
  let mut types := 0
  let mut trivialTypes := 0
  let mut values := 0
  let mut trivialValues := 0
  for h : i in [0:args.size] do
    let arg := args[i]
    let some (bi, dom) := doms[i]? | continue
    if bi == .instImplicit then continue
    if (telescope dom).2.isSort then
      types := types + 1
      if isTrivialCarrier arg then trivialTypes := trivialTypes + 1
    else
      values := values + 1
      if isTrivialValue arg then trivialValues := trivialValues + 1
  if types > 0 then return trivialTypes == types
  return values > 0 && trivialValues == values

/-- Facts a conclusion establishes: conjuncts, the body of an existential at a rigid unknown, and
whatever a plain project predicate unfolds to. `stop` marks the predicates to report. -/
private partial def factsOf (env : Environment) (isOurs : Name → Bool) (stop : NameSet)
    (e : Expr) (fuel : Nat) : MetaM (Array Expr) := do
  if fuel == 0 then return #[]
  let core := (← instantiateMVars e).consumeMData
  if core.isAppOfArity ``And 2 then
    return (← factsOf env isOurs stop (core.getArg! 0) (fuel - 1)) ++
      (← factsOf env isOurs stop (core.getArg! 1) (fuel - 1))
  if core.isAppOfArity ``Exists 2 then
    let w ← mkFreshExprMVar (core.getArg! 0) (kind := .syntheticOpaque)
    return ← factsOf env isOurs stop ((core.getArg! 1).beta #[w]) (fuel - 1)
  match core with
  | .letE _ _ v b _ => return ← factsOf env isOurs stop (b.instantiate1 v) (fuel - 1)
  | _ => pure ()
  match core.getAppFn with
  | .const h ls =>
    if stop.contains h then return #[core]
    if isPlainPredicate env isOurs h then
      match env.find? h with
      | some (.defnInfo v) =>
        if v.levelParams.length == ls.length then
          return ← factsOf env isOurs stop
            ((v.value.instantiateLevelParams v.levelParams ls).beta core.getAppArgs) (fuel - 1)
        else return #[]
      | _ => return #[]
    else if isOurs h && isPredicate env h then return #[core]
    else return #[]
  | _ => return #[]

private def vacuousHead (n : Name) : Bool :=
  n == ``False.elim || n == ``absurd || n == ``Empty.elim || n == ``PEmpty.elim ||
  n == ``sorryAx || n == ``False.rec || n == ``Empty.rec || n == ``False.casesOn

private def passThroughHead (env : Environment) (n : Name) : Bool :=
  n == ``And.left || n == ``And.right || n == ``id || n == ``Eq.mp || n == ``Eq.mpr ||
  n == ``cast || env.isProjectionFn n

/-- The argument is a proof built from a lemma or constructor, not a hypothesis handed on. -/
private partial def isDirectProof (env : Environment) (e : Expr) : Bool :=
  let c := e.consumeMData
  match c with
  | .lam _ _ b _ => isDirectProof env b
  | .letE _ _ v b _ => isDirectProof env (b.instantiate1 v)
  | .proj _ _ b => isDirectProof env b
  | _ =>
    match c.getAppFn with
    | .lam .. => isDirectProof env c.headBeta
    | .const n _ =>
      if vacuousHead n then false
      else if n == ``letFun && c.getAppNumArgs == 4 then
        isDirectProof env ((c.getArg! 3).beta #[c.getArg! 2])
      else if passThroughHead env n then
        match c.getAppArgs.back? with
        | some last => isDirectProof env last
        | none => false
      else true
    | _ => false

structure PremiseThm where
  /-- Binders up to and including the last predicate premise. -/
  arity : Nat
  /-- Binder position and the project predicates assumed there. -/
  slots : Array (Nat × Array Name)

structure ProducerFact where
  decl : Name
  trivial : Bool
  assumes : Array Name

structure Site where
  consumer : Name
  pred : Name
  trivial : Bool

private def isWitnessName (n : Name) : Bool :=
  containsWord (toString (privateToUserName n)).toLower "witness"

private def moduleDir (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some idx =>
    let m := env.header.moduleNames[idx.toNat]!
    toString m.getPrefix
  | none => "<local>"

/-- Predicate premises a declaration assumes, or `none` when a `Fact`-style instance binder can
smuggle in anything. -/
private def assumedPreds (env : Environment) (isOurs : Name → Bool) (wanted : NameSet)
    (type : Expr) : Option (Array Name) := Id.run do
  let mut out : Array Name := #[]
  for (bi, binder) in (telescope type).1 do
    let core := (telescope binder).2
    if core.isSort then continue
    if bi == .instImplicit then
      if isFactHead core then return none
      out := out ++ binder.getUsedConstants.filter wanted.contains
    else
      out := out ++ collectPremisePreds env isOurs binder 8
  return some out

/-- Applications of premise-carrying theorems inside `value`, each with its arguments. -/
private def premiseSites (thms : Std.HashMap Name PremiseThm) (value : Expr) :
    Array (Name × Array Expr) := Id.run do
  let mut todo := [value]
  let mut seen : Std.HashSet Expr := {}
  let mut out := #[]
  while true do
    match todo with
    | [] => break
    | x :: rest =>
      todo := rest
      if seen.contains x then continue
      seen := seen.insert x
      match x with
      | .app .. =>
        let fn := x.getAppFn
        let args := x.getAppArgs
        if let .const n _ := fn then
          if let some t := thms[n]? then
            if args.size ≥ t.arity then out := out.push (n, args)
        todo := fn :: args.toList ++ todo
      | .lam _ t b _ | .forallE _ t b _ => todo := t :: b :: todo
      | .letE _ t v b _ => todo := t :: v :: b :: todo
      | .mdata _ b | .proj _ _ b => todo := b :: todo
      | _ => pure ()
  return out

private def closesReflexively (t : Expr) : MetaM Bool := do
  let c := (← whnfR (← instantiateMVars t)).consumeMData
  if c.isConstOf ``True then return true
  if c.isAppOfArity ``Eq 3 then return ← withReducible <| isDefEqGuarded (c.getArg! 1) (c.getArg! 2)
  if c.isAppOfArity ``Iff 2 then return ← withReducible <| isDefEqGuarded (c.getArg! 0) (c.getArg! 1)
  if c.isAppOfArity ``LE.le 4 then
    if (c.getArg! 0).isConstOf ``Nat then
      return ← withReducible <| isDefEqGuarded (c.getArg! 2) (c.getArg! 3)
  return false

/-- Search for one instantiation at which every goal is established. A goal is closed by a fact
already in hand or by a producer whose own project premises are closed the same way and whose
other premises hold by reflexivity. Existential witnesses are rigid, so `(∃ n, P n) ∧ (∃ n, Q n)`
does not establish `P n` and `Q n` together. -/
private partial def solveJoint (env : Environment) (isOurs : Name → Bool) (stop : NameSet)
    (producers : Std.HashMap Name (Array Name)) (budget : IO.Ref Nat)
    (goals : List Expr) (facts : Array Expr) (fuel : Nat) : MetaM Bool := do
  match goals with
  | [] => return true
  | g :: gs =>
    let g ← instantiateMVars g
    let some h := headConst g | return false
    for f in facts do
      if (← budget.get) == 0 then return false
      budget.modify (· - 1)
      let s ← saveState
      if ← withReducible <| isDefEqGuarded f g then
        if ← solveJoint env isOurs stop producers budget gs facts fuel then return true
      s.restore
    if fuel == 0 then return false
    for d in (producers.getD h #[]).extract 0 24 do
      if (← budget.get) == 0 then return false
      let s ← saveState
      let found ← (do
        let c ← mkConstWithFreshMVarLevels d
        let (ms, _, concl) ← forallMetaTelescope (← inferType c)
        let newFacts ← factsOf env isOurs stop concl 12
        let mut sub : Array Expr := #[]
        let mut sides : Array Expr := #[]
        for m in ms do
          let t ← instantiateMVars (← inferType m)
          unless ← isProp t do continue
          for conj in splitAnd t do
            match headConst conj with
            | some q =>
              if isOurs q && isPredicate env q then sub := sub.push conj
              else sides := sides.push conj
            | none => sides := sides.push conj
        let mut ok := false
        for f in newFacts do
          unless headConst f == some h do continue
          budget.modify (· - 1)
          let s' ← saveState
          if ← withReducible <| isDefEqGuarded f g then
            if ← sides.allM closesReflexively then
              if ← solveJoint env isOurs stop producers budget (sub.toList ++ gs)
                  (facts ++ newFacts) (fuel - 1) then
                ok := true
                break
          s'.restore
        pure ok) <|> pure false
      if found then return true
      s.restore
    return false

structure GateResult where
  /-- The declaration a finding is about, and the finding. -/
  findings : Array (Name × String) := #[]
  report : Array String := #[]
  /-- Theorems with predicate premises, and those predicates. -/
  assumed : Array (Name × Array Name) := #[]
  /-- Assumed predicates the gate found no producer or discharging consumer for. -/
  unestablished : Array Name := #[]

/-- A project predicate assumed by some theorem must be established somewhere: by a producer (a
theorem, definition or constructor that concludes it without assuming it, at an instance that is
not `Unit`, `Empty` or an empty collection) or by a consumer that applies the theorem with the
premise proved outright. Under `strictTelescopes`, a theorem with two or more predicate premises
also needs them established together, by one such consumer or by producers that unify at a shared
instantiation. -/
def premiseGate (env : Environment) (decls : Array (Name × ConstantInfo))
    (isOurs : Name → Bool) (opts : Opts) : MetaM GateResult := do
  -- Predicates assumed by theorems, and the theorems that assume them.
  let mut premises : Std.HashMap Name Nat := {}
  let mut thms : Std.HashMap Name PremiseThm := {}
  for (name, info) in decls do
    unless info matches .thmInfo _ && !isAutoGeneratedDecl env name do continue
    let mut seen : NameSet := {}
    let mut slots : Array (Nat × Array Name) := #[]
    let binders := (telescope info.type).1
    for h : i in [0:binders.size] do
      let preds := collectPremisePreds env isOurs binders[i].2 8
      unless preds.isEmpty do slots := slots.push (i, preds)
      for p in preds do
        unless seen.contains p do
          seen := seen.insert p
          premises := premises.insert p (premises.getD p 0 + 1)
    if let some (last, _) := slots.back? then
      thms := thms.insert name { arity := last + 1, slots }
  let wanted : NameSet := premises.fold (fun acc p _ => acc.insert p) {}
  -- Producers.
  let mut produced : Std.HashMap Name (Array ProducerFact) := {}
  let mut byHead : Std.HashMap Name (Array (Nat × Name)) := {}
  for (name, info) in decls do
    match info with
    | .thmInfo _ | .defnInfo _ | .ctorInfo _ => pure ()
    | _ => continue
    if isAutoGeneratedDecl env name then continue
    unless info.type.getUsedConstants.any (fun c => isOurs c && isPredicate env c) do continue
    let some assumes := assumedPreds env isOurs wanted info.type | continue
    let facts ← isolated <| (do
      let (_, _, concl) ← forallMetaTelescope info.type
      let fs ← factsOf env isOurs wanted concl 12
      fs.mapM instantiateMVars) <|> pure #[]
    let mut indexed : NameSet := {}
    for fact in facts do
      let some h := headConst fact | continue
      if h == name || assumes.contains h then continue
      let producer : ProducerFact := { decl := name, trivial := isTrivialInstance env fact, assumes }
      produced := produced.alter h fun old => some ((old.getD #[]).push producer)
      unless indexed.contains h do
        indexed := indexed.insert h
        byHead := byHead.alter h fun old => some ((old.getD #[]).push (assumes.size, name))
  -- Consumers.
  let mut sites : Array Site := #[]
  let mut jointly : NameSet := {}
  unless thms.isEmpty do
    for (name, info) in decls do
      let some value := info.value? (allowOpaque := true) | continue
      unless value.getUsedConstants.any thms.contains do continue
      for (t, args) in premiseSites thms value do
        if t == name then continue
        let some pt := thms[t]? | continue
        let some tinfo := env.find? t | continue
        let binders := (telescope tinfo.type).1
        let mut allDirect := true
        for (i, _) in pt.slots do
          let some arg := args[i]? | continue
          unless isDirectProof env arg do
            allDirect := false
            continue
          let some (_, dom) := binders[i]? | continue
          let inst := (telescope (dom.instantiateRev (args.extract 0 i))).2
          for conj in splitAnd inst do
            let some p := headConst conj | continue
            if wanted.contains p then
              sites := sites.push { consumer := name, pred := p, trivial := isTrivialInstance env conj }
        if allDirect then jointly := jointly.insert t
  -- Least fixed point of "established".
  let establish := fun (skip : Name → Bool) => Id.run do
    let mut ok : NameSet := {}
    for s in sites do
      if !s.trivial && !skip s.consumer then ok := ok.insert s.pred
    for _ in [0:64] do
      let mut changed := false
      for (p, fs) in produced do
        if ok.contains p then continue
        if fs.any fun f => !f.trivial && !skip f.decl && f.assumes.all ok.contains then
          ok := ok.insert p
          changed := true
      if !changed then break
    return ok
  let ok := establish fun _ => false
  let mut errors : Array (Name × String) := #[]
  let mut report : Array String := #[]
  let mut unestablished : Array Name := #[]
  for (p, n) in premises do
    if ok.contains p then continue
    unestablished := unestablished.push p
    let disp := privateToUserName p
    let onlyTrivial := (produced.getD p #[]).find? (·.trivial)
    match onlyTrivial with
    | some f =>
      errors := errors.push <| Prod.mk p <|
        s!"premise established only on a trivial instance: {disp} (by {privateToUserName f.decl}), assumed by {n} theorem(s)"
    | none =>
      errors := errors.push <| Prod.mk p <|
        s!"premise never established: {disp}, assumed by {n} theorem(s) and proved or discharged by none"
  if opts.strictTelescopes then
    let producers : Std.HashMap Name (Array Name) := byHead.fold (init := {}) fun acc h ds =>
      acc.insert h ((ds.qsort fun a b => a.1 < b.1).map (·.2))
    for (name, _) in decls do
      unless thms.contains name do continue
      if jointly.contains name then continue
      let verdict ← isolated <| (do
        let c ← mkConstWithFreshMVarLevels name
        let (ms, _, _) ← forallMetaTelescope (← inferType c)
        let mut goals : Array Expr := #[]
        for m in ms do
          let t ← instantiateMVars (← inferType m)
          for conj in splitAnd t do
            if (headConst conj).any wanted.contains then goals := goals.push conj
        if goals.size < 2 then return none
        let budget ← IO.mkRef 600
        let found ← bounded 2000000 <|
          solveJoint env isOurs wanted producers budget goals.toList #[] 4
        return some (found, goals.filterMap headConst)) <|> pure none
      if let some (false, heads) := verdict then
        errors := errors.push <| Prod.mk name <|
          s!"premises without joint evidence: {privateToUserName name} requires {heads.map privateToUserName}"
  if opts.witnessReport then
    let okWithout := establish isWitnessName
    for (p, fs) in produced do
      for f in fs do
        unless isWitnessName f.decl do continue
        let verdict := if okWithout.contains p then "unnecessary"
          else if f.trivial then "trivial-instance" else "needed"
        report := report.push <|
          s!"witness-report: {verdict} {moduleDir env f.decl} {privateToUserName f.decl} for {privateToUserName p}"
  let assumed := thms.fold (init := #[]) fun acc t pt =>
    acc.push (t, pt.slots.foldl (fun ps (_, qs) => ps ++ qs) #[])
  return { findings := errors, report, assumed, unestablished }

/-! ### Statements that only observe the shape of a result

`spec.shape_only_coverage`. Reported, not failed: a function with only a length lemma is
under-specified, but no statement about it says more than it means. -/

private def shapeField (env : Environment) (proj : Name) : Bool := Id.run do
  let .str _ field := proj | return false
  unless ["size", "len", "numslots"].any (fun pattern : String => containsWord field.toLower pattern) do
    return false
  let some ci := env.find? proj | return false
  let result := ci.type.getForallBody
  return result.isConstOf ``Nat || result.isConstOf ``UInt32

private def shapeObserver (n : Name) : Bool :=
  [``ByteArray.size, ``Array.size, ``List.length, ``String.length, ``Option.isSome,
   ``Option.isNone, ``Except.isOk, ``ByteArray.isEmpty, ``Array.isEmpty, ``List.isEmpty,
   ``String.isEmpty].contains n

/-- For each root mentioned in a statement: is every mention under a size, tag or emptiness
observer? -/
private def shapeObservations (env : Environment) (roots : NameSet) (type : Expr) :
    Std.HashMap Name Bool := Id.run do
  let mut seen : Std.HashSet (Expr × Bool) := {}
  let mut todo : List (Expr × Bool) := [(type, false)]
  let mut uses : Std.HashMap Name Bool := {}
  while true do
    match todo with
    | [] => break
    | key@(e, shape) :: rest =>
      todo := rest
      if seen.contains key then continue
      seen := seen.insert key
      match e with
      | .app .. | .const .. =>
        let fn := e.getAppFn.consumeMData
        let args := e.getAppArgs
        let mut receiver := false
        if let .const n _ := fn then
          if roots.contains n then uses := uses.insert n (shape && uses.getD n true)
          receiver := shapeObserver n || (env.getProjectionFnInfo? n).any fun info =>
            args.size == info.numParams + 1 && (shape || shapeField env n)
        else
          todo := (fn, false) :: todo
        for h : i in [0:args.size] do
          todo := (args[i], receiver && i + 1 == args.size) :: todo
      | .proj s i v =>
        let proj := (getStructureInfo? env s).bind (·.getProjFn? i)
        todo := (v, shape || proj.any (shapeField env)) :: todo
      | .forallE _ t b _ | .lam _ t b _ => todo := (t, false) :: (b, false) :: todo
      | .letE _ t v b _ => todo := (t, false) :: (b.instantiate1 v, shape) :: todo
      | .mdata _ b => todo := (b, shape) :: todo
      | _ => pure ()
  return uses

/-- Executable project functions all of whose public theorems only observe the shape of what
they return. -/
def shapeOnlyCoverage (env : Environment) (decls : Array (Name × ConstantInfo)) :
    Array String := Id.run do
  let mut roots : NameSet := {}
  for (name, info) in decls do
    let .defnInfo d := info | continue
    if isAutoGeneratedDecl env name || isPrivateName name || isInstanceCore env name then continue
    let result := d.type.getForallBody
    if result.isProp || result.isSort || Lean.isNoncomputable env name then continue
    roots := roots.insert name
  let mut index : Std.HashMap Name (Bool × Nat) := {}
  for (name, info) in decls do
    let .thmInfo th := info | continue
    if isAutoGeneratedDecl env name || isPrivateName name then continue
    for (f, shape) in shapeObservations env roots th.type do
      let (only, count) := index.getD f (true, 0)
      index := index.insert f (only && shape, count + 1)
  let mut out := #[]
  for (f, (only, count)) in index do
    if only then
      out := out.push
        s!"coverage: {privateToUserName f} has {count} theorem(s), all about size, tag or emptiness"
  return out

/-! ### Driver -/

def runMeta {α : Type} (env : Environment) (x : MetaM α) : IO α := do
  let ctx : Core.Context :=
    { fileName := "<aurora-lint>", fileMap := default, maxRecDepth := 8192, maxHeartbeats := 0 }
  let (r, _) ← (Meta.MetaM.run' x).toIO ctx { env }
  return r

/-- Every statement-shape check except the tactic probes. -/
def auditStatements (env : Environment) (decls : Array (Name × ConstantInfo))
    (isOurs : Name → Bool) (opts : Opts) : MetaM GateResult := do
  let mut findings : Array (Name × String) := #[]
  -- Definitions.
  let mut shapes : Std.HashMap Name DefShape := {}
  for (name, info) in decls do
    let .defnInfo d := info | continue
    if isAutoGeneratedDecl env name || name.isInternalDetail || isInstanceCore env name then continue
    if let some s ← observing? (defShape d) then shapes := shapes.insert name s
  let dead := deadTable shapes
  let mut constFns : NameSet := {}
  for (name, s) in shapes do
    let some (.defnInfo d) := env.find? name | continue
    let disp := privateToUserName name
    let result := d.type.getForallBody
    if isConstantFn s (dead.getD name #[]) then
      constFns := constFns.insert name
      if result.isProp && triviallyTrue s.body then pure ()
      else if result.isProp || result.isConstOf ``Bool then
        findings := findings.push <| Prod.mk name <|
          s!"shape[constant-checker]: definition {disp} gives the same answer for every input"
    if result.isProp && s.full && s.data.any id && triviallyTrue s.body then
      findings := findings.push <| Prod.mk name <|
        s!"shape[trivial-predicate]: predicate {disp} holds of every input"
  -- Theorems.
  for (name, info) in decls do
    let .thmInfo d := info | continue
    if isAutoGeneratedDecl env name then continue
    let disp := privateToUserName name
    if isClosedFixtureUnderUniversalName env isOurs name d.type then
      findings := findings.push <| Prod.mk name <|
        s!"shape[closed-fixture]: theorem {disp} has a universal name and only runs its subject on closed inputs"
    if let some (some label) ← observing? (restatesPremise env isOurs d) then
      findings := findings.push <| Prod.mk name <|
        s!"shape[restates-premise]: theorem {disp} concludes what it is handed: {label}"
    if let some es ← observing? (ignoredInputs dead constFns d) then
      findings := findings ++ es.map (Prod.mk name)
  findings := findings ++ (← recordHypotheses env decls)
  let gate ← premiseGate env decls isOurs opts
  let coverage := if opts.coverage then shapeOnlyCoverage env decls else #[]
  return { gate with findings := findings ++ gate.findings, report := gate.report ++ coverage }

/-- Tactic probes, split across `jobs` threads. Each thread has its own elaborator state. -/
def auditPremiseProbes (env : Environment) (decls : Array (Name × ConstantInfo))
    (isOurs : Name → Bool) (opts : Opts) : IO (Array (Name × String) × Array String) := do
  let thms : Array TheoremVal := decls.filterMap fun (name, info) =>
    match info with
    | .thmInfo d => if isAutoGeneratedDecl env name then none else some d
    | _ => none
  let jobs := max 1 opts.jobs
  let mut chunks : Array (Array TheoremVal) := Array.replicate jobs #[]
  for h : i in [0:thms.size] do
    chunks := chunks.modify (i % jobs) (·.push thms[i])
  let log ← IO.mkRef ({} : Std.HashMap String Nat)
  let tasks ← chunks.mapM fun chunk => IO.asTask (prio := .dedicated) <| runMeta env do
    let mut out : Array (Name × String) := #[]
    for d in chunk do
      if let some es ← observing? (premiseProbe env isOurs d opts.refuteHeartbeats log) then
        out := out ++ es.map (Prod.mk d.name)
    return out
  let mut out := #[]
  for t in tasks do
    out := out ++ (← IO.ofExcept t.get)
  let counts := (← log.get).toArray.qsort fun a b => a.2 > b.2
  let report := (counts.extract 0 4).map fun (k, n) => s!"premise probes: {n} {k}"
  return (out, report)

/-- The rule a finding was reported under: its text up to the first colon. -/
def ruleOf (text : String) : String :=
  (text.splitOn ":").headD text

/-- Findings by declaration, for tools that grade theorems: which are flagged, which assume a
predicate nothing establishes, and which modules were looked at. -/
def findingsJson (modules : Array Name) (theorems : Nat) (findings : Array (Name × String))
    (gate : GateResult) : Json :=
  let name (n : Name) : Json := toString (privateToUserName n)
  Json.mkObj
    [ ("lintedModules", Json.arr (modules.map fun m => (toString m : Json))),
      ("theorems", theorems),
      ("findings", Json.arr (findings.map fun (d, text) =>
        Json.mkObj [("decl", name d), ("rule", ruleOf text), ("text", text)])),
      ("assumed", Json.mkObj (gate.assumed.toList.map fun (t, ps) =>
        (toString (privateToUserName t), Json.arr (ps.map name)))),
      ("unestablished", Json.arr (gate.unestablished.map name)) ]

end Shape

end Aurora.Lint
