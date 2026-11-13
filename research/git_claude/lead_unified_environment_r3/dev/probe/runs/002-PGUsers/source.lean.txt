import AcceptBlockSpine
import ActualBetaCommonQuotientTarget
import ActualBetaDecomposition
import ActualBetaRecognitionTarget
import ActualCoreMembership
import BetaCutCappedLayersProof
import BetaGeneralAdapter
import BetaIntAudit
import BetaIntFieldsTarget
import BetaIntFromFields
import BetaRecognitionAdapter
import BetaScalarCover
import BetaSphereUniform
import BlockSpineInstances
import CanonCharts
import CappedLayersTarget
import ControlledSBPlacementTarget
import ControlledSBPlacementTargetR2
import ControlledSBPlacementTargetR3
import CorrectedCarrier
import CorrectedPresentationTarget
import CorrectedQuotient
import CorrectedRegions
import CorrectedStageR3
import CylinderInjective
import CylinderPieces
import CylinderSurjective
import EdgeCalibrationFrozenTypes
import EdgeCalibrationSpecialization
import EdgeCalibrationTarget
import FiniteSpinesInstances
import FiniteSpinesTarget
import GeneratorPositive
import JointAssociationTarget
import JointMeetingChecks
import JointMeetingTarget
import LocalAdmissibleCollar
import LocalCollarTarget
import PlacementAliasR2
import PlacementGeometry
import PlacementGeometryR2
import PlacementGeometryR3
import PlacementProjection
import PlacementProjectionR2
import PlacementProjectionR3
import PlacementRequestDiagram
import PlacementSanityR2
import PlacementSanityR3
import PlacementSuppliersR3
import PositiveGeometry
import PrefixComparisonCore
import PrefixComparisonProof
import PrefixComparisonTarget
import R34Carrier
import R34Instances
import R34IntersectionDefs
import R34LowSpinePi1
import R34R2Sanity
import R34Row3
import R34Row3R2
import R34Row4
import R34Row4R2
import R34SpineConverse
import R34Transfer
import R34ZeroNegligible
import RawComparisonTargetR3
import RequestBridgeTarget
import ReviewChecks
import RootChartRoom
import Row3Caps
import Row3LowNonterminal
import Row3Output
import Section10SupplierImportsR3
import SmoothStageReduction
import SmoothStageSanity
import SmoothStageTargets
import SpineCandidate
import SpineRelative
import SpineRestrictions
import SpinesR3Instances
import SpinesR3Target
import StageInterior
import StandardRootChart
import Theorem51DecompositionR2
import TorusOff
import ZeroBijective
import ZeroCoordinates
import ZeroGeometry
import ZeroRelative
import Lean
open Lean Elab Command
run_cmd do
  let env := (← getEnv).setExporting false
  let mn := env.header.moduleNames
  let some pgIdx := env.getModuleIdx? `PlacementGeometry | throwError "no PG"
  let diff : Std.HashSet Name := Std.HashSet.ofList [`Poincare4D.PlacementContract.BlockSpine._sizeOf_1, `Poincare4D.PlacementContract.BlockSpine.casesOn, `Poincare4D.PlacementContract.BlockSpine.mk, `Poincare4D.PlacementContract.BlockSpine.mk._flat_ctor, `Poincare4D.PlacementContract.BlockSpine.mk.inj, `Poincare4D.PlacementContract.BlockSpine.mk.injEq, `Poincare4D.PlacementContract.BlockSpine.mk.noConfusion, `Poincare4D.PlacementContract.BlockSpine.mk.sizeOf_spec, `Poincare4D.PlacementContract.BlockSpine.negative_eq, `Poincare4D.PlacementContract.BlockSpine.noConfusion, `Poincare4D.PlacementContract.BlockSpine.noConfusionType, `Poincare4D.PlacementContract.BlockSpine.projection_edge, `Poincare4D.PlacementContract.BlockSpine.rec, `Poincare4D.PlacementContract.BlockSpine.recOn, `Poincare4D.PlacementContract.EdgeFillSource, `Poincare4D.PlacementContract.EdgeFilled, `Poincare4D.PlacementContract.ZeroFramingCalibration._sizeOf_1, `Poincare4D.PlacementContract.ZeroFramingCalibration.casesOn, `Poincare4D.PlacementContract.ZeroFramingCalibration.edgeFill, `Poincare4D.PlacementContract.ZeroFramingCalibration.edge_outer_eq, `Poincare4D.PlacementContract.ZeroFramingCalibration.mk, `Poincare4D.PlacementContract.ZeroFramingCalibration.mk._flat_ctor, `Poincare4D.PlacementContract.ZeroFramingCalibration.mk.inj, `Poincare4D.PlacementContract.ZeroFramingCalibration.mk.injEq, `Poincare4D.PlacementContract.ZeroFramingCalibration.mk.noConfusion, `Poincare4D.PlacementContract.ZeroFramingCalibration.mk.sizeOf_spec, `Poincare4D.PlacementContract.ZeroFramingCalibration.noConfusion, `Poincare4D.PlacementContract.ZeroFramingCalibration.noConfusionType, `Poincare4D.PlacementContract.ZeroFramingCalibration.rec, `Poincare4D.PlacementContract.ZeroFramingCalibration.recOn, `Poincare4D.PlacementContract.edgeFillRel, `Poincare4D.PlacementContract.edgeFillRel._proof_1]
  for m in #[`AcceptBlockSpine, `ActualBetaCommonQuotientTarget, `ActualBetaDecomposition, `ActualBetaRecognitionTarget, `ActualCoreMembership, `BetaCutCappedLayersProof, `BetaGeneralAdapter, `BetaIntAudit, `BetaIntFieldsTarget, `BetaIntFromFields, `BetaRecognitionAdapter, `BetaScalarCover, `BetaSphereUniform, `BlockSpineInstances, `CanonCharts, `CappedLayersTarget, `ControlledSBPlacementTarget, `ControlledSBPlacementTargetR2, `ControlledSBPlacementTargetR3, `CorrectedCarrier, `CorrectedPresentationTarget, `CorrectedQuotient, `CorrectedRegions, `CorrectedStageR3, `CylinderInjective, `CylinderPieces, `CylinderSurjective, `EdgeCalibrationFrozenTypes, `EdgeCalibrationSpecialization, `EdgeCalibrationTarget, `FiniteSpinesInstances, `FiniteSpinesTarget, `GeneratorPositive, `JointAssociationTarget, `JointMeetingChecks, `JointMeetingTarget, `LocalAdmissibleCollar, `LocalCollarTarget, `PlacementAliasR2, `PlacementGeometry, `PlacementGeometryR2, `PlacementGeometryR3, `PlacementProjection, `PlacementProjectionR2, `PlacementProjectionR3, `PlacementRequestDiagram, `PlacementSanityR2, `PlacementSanityR3, `PlacementSuppliersR3, `PositiveGeometry, `PrefixComparisonCore, `PrefixComparisonProof, `PrefixComparisonTarget, `R34Carrier, `R34Instances, `R34IntersectionDefs, `R34LowSpinePi1, `R34R2Sanity, `R34Row3, `R34Row3R2, `R34Row4, `R34Row4R2, `R34SpineConverse, `R34Transfer, `R34ZeroNegligible, `RawComparisonTargetR3, `RequestBridgeTarget, `ReviewChecks, `RootChartRoom, `Row3Caps, `Row3LowNonterminal, `Row3Output, `Section10SupplierImportsR3, `SmoothStageReduction, `SmoothStageSanity, `SmoothStageTargets, `SpineCandidate, `SpineRelative, `SpineRestrictions, `SpinesR3Instances, `SpinesR3Target, `StageInterior, `StandardRootChart, `Theorem51DecompositionR2, `TorusOff, `ZeroBijective, `ZeroCoordinates, `ZeroGeometry, `ZeroRelative] do
    let some idx := env.getModuleIdx? m | IO.println s!"M\t{m}\tNOT_LOADED"; continue
    let md := env.header.moduleData[idx.toNat]!
    let mut pg : Std.HashSet Name := {}
    let mut dd : Std.HashSet Name := {}
    let mut unk : Std.HashSet Name := {}
    for ci in md.constants do
      for u in ci.getUsedConstantsAsSet.toArray do
        match env.getModuleIdxFor? u with
        | some j => if j == pgIdx then pg := pg.insert u; if diff.contains u then dd := dd.insert u
        | none => if !(env.contains u) then unk := unk.insert u
    let imps := md.imports.map (·.module) |>.filter (fun i => (env.getModuleIdx? i).isSome && #[`AcceptBlockSpine, `ActualBetaCommonQuotientTarget, `ActualBetaDecomposition, `ActualBetaRecognitionTarget, `ActualCoreMembership, `BetaCutCappedLayersProof, `BetaGeneralAdapter, `BetaIntAudit, `BetaIntFieldsTarget, `BetaIntFromFields, `BetaRecognitionAdapter, `BetaScalarCover, `BetaSphereUniform, `BlockSpineInstances, `CanonCharts, `CappedLayersTarget, `ControlledSBPlacementTarget, `ControlledSBPlacementTargetR2, `ControlledSBPlacementTargetR3, `CorrectedCarrier, `CorrectedPresentationTarget, `CorrectedQuotient, `CorrectedRegions, `CorrectedStageR3, `CylinderInjective, `CylinderPieces, `CylinderSurjective, `EdgeCalibrationFrozenTypes, `EdgeCalibrationSpecialization, `EdgeCalibrationTarget, `FiniteSpinesInstances, `FiniteSpinesTarget, `GeneratorPositive, `JointAssociationTarget, `JointMeetingChecks, `JointMeetingTarget, `LocalAdmissibleCollar, `LocalCollarTarget, `PlacementAliasR2, `PlacementGeometry, `PlacementGeometryR2, `PlacementGeometryR3, `PlacementProjection, `PlacementProjectionR2, `PlacementProjectionR3, `PlacementRequestDiagram, `PlacementSanityR2, `PlacementSanityR3, `PlacementSuppliersR3, `PositiveGeometry, `PrefixComparisonCore, `PrefixComparisonProof, `PrefixComparisonTarget, `R34Carrier, `R34Instances, `R34IntersectionDefs, `R34LowSpinePi1, `R34R2Sanity, `R34Row3, `R34Row3R2, `R34Row4, `R34Row4R2, `R34SpineConverse, `R34Transfer, `R34ZeroNegligible, `RawComparisonTargetR3, `RequestBridgeTarget, `ReviewChecks, `RootChartRoom, `Row3Caps, `Row3LowNonterminal, `Row3Output, `Section10SupplierImportsR3, `SmoothStageReduction, `SmoothStageSanity, `SmoothStageTargets, `SpineCandidate, `SpineRelative, `SpineRestrictions, `SpinesR3Instances, `SpinesR3Target, `StageInterior, `StandardRootChart, `Theorem51DecompositionR2, `TorusOff, `ZeroBijective, `ZeroCoordinates, `ZeroGeometry, `ZeroRelative].contains i)
    IO.println s!"M\t{m}\tpgRefs={pg.size}\tdiff={dd.toList}\tunknown={unk.toList}\timportsAmong={imps}"
