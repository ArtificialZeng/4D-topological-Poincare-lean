import H2R5PortAudit
import H2R5PortBridgeTarget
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
  let kenv := env.toKernelEnv
  let opts ← getOptions
  let some pgIdx := env.getModuleIdx? `PlacementGeometry | throwError "no PG"
  let mut checked : Nat := 0
  let mut failed : Nat := 0
  let mut modsFailed : Array Name := #[]
  for m in #[`H2R5PortAudit, `H2R5PortBridgeTarget, `AcceptBlockSpine, `ActualBetaCommonQuotientTarget, `ActualBetaDecomposition, `ActualBetaRecognitionTarget, `ActualCoreMembership, `BetaCutCappedLayersProof, `BetaGeneralAdapter, `BetaIntAudit, `BetaIntFieldsTarget, `BetaIntFromFields, `BetaRecognitionAdapter, `BetaScalarCover, `BetaSphereUniform, `BlockSpineInstances, `CanonCharts, `CappedLayersTarget, `ControlledSBPlacementTarget, `ControlledSBPlacementTargetR2, `ControlledSBPlacementTargetR3, `CorrectedCarrier, `CorrectedPresentationTarget, `CorrectedQuotient, `CorrectedRegions, `CorrectedStageR3, `CylinderInjective, `CylinderPieces, `CylinderSurjective, `EdgeCalibrationFrozenTypes, `EdgeCalibrationSpecialization, `EdgeCalibrationTarget, `FiniteSpinesInstances, `FiniteSpinesTarget, `GeneratorPositive, `JointAssociationTarget, `JointMeetingChecks, `JointMeetingTarget, `LocalAdmissibleCollar, `LocalCollarTarget, `PlacementAliasR2, `PlacementGeometryR2, `PlacementGeometryR3, `PlacementProjection, `PlacementProjectionR2, `PlacementProjectionR3, `PlacementRequestDiagram, `PlacementSanityR2, `PlacementSanityR3, `PlacementSuppliersR3, `PositiveGeometry, `PrefixComparisonCore, `PrefixComparisonProof, `PrefixComparisonTarget, `R34Carrier, `R34Instances, `R34IntersectionDefs, `R34LowSpinePi1, `R34R2Sanity, `R34Row3, `R34Row3R2, `R34Row4, `R34Row4R2, `R34SpineConverse, `R34Transfer, `R34ZeroNegligible, `RawComparisonTargetR3, `RequestBridgeTarget, `ReviewChecks, `RootChartRoom, `Row3Caps, `Row3LowNonterminal, `Row3Output, `Section10SupplierImportsR3, `SmoothStageReduction, `SmoothStageSanity, `SmoothStageTargets, `SpineCandidate, `SpineRelative, `SpineRestrictions, `SpinesR3Instances, `SpinesR3Target, `StageInterior, `StandardRootChart, `Theorem51DecompositionR2, `TorusOff, `ZeroBijective, `ZeroCoordinates, `ZeroGeometry, `ZeroRelative] do
    let some idx := env.getModuleIdx? m | throwError s!"not loaded {m}"
    let md := env.header.moduleData[idx.toNat]!
    let mut mfail : Nat := 0
    for ci in md.constants do
      let used := ci.getUsedConstantsAsSet.toArray
      if !(used.any fun u => env.getModuleIdxFor? u == some pgIdx || !(env.contains u)) then continue
      let tn := `_recheckT ++ ci.name
      let vn := `_recheckV ++ ci.name
      let mut decls : Array Declaration := #[.axiomDecl {name := tn, levelParams := ci.levelParams, type := ci.type, isUnsafe := ci.isUnsafe}]
      match ci with
      | .thmInfo t => decls := decls.push (.thmDecl {name := vn, levelParams := t.levelParams, type := t.type, value := t.value})
      | .defnInfo d => if d.safety == .safe then decls := decls.push (.defnDecl {name := vn, levelParams := d.levelParams, type := d.type, value := d.value, hints := .opaque, safety := .safe})
      | .opaqueInfo o => if !o.isUnsafe then decls := decls.push (.opaqueDecl {name := vn, levelParams := o.levelParams, type := o.type, value := o.value, isUnsafe := false})
      | _ => pure ()
      for d in decls do
        checked := checked + 1
        match kenv.addDecl opts d with
        | .ok _ => pure ()
        | .error e =>
          failed := failed + 1; mfail := mfail + 1
          let msg ← (e.toMessageData opts).toString
          if failed ≤ 25 then IO.println s!"FAIL\t{m}\t{ci.name}\t{(String.mk ((msg.toList.take 300).map fun c => if c == '\n' then ' ' else c))}"
    if mfail > 0 then modsFailed := modsFailed.push m
    IO.println s!"MOD\t{m}\tfailures={mfail}"
  IO.println s!"SUMMARY checked={checked} failed={failed} modulesFailed={modsFailed}"
  if failed > 0 then throwError m!"recheck failures: {failed}"
