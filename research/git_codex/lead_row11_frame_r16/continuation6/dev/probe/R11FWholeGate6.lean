import Lean
import R11FActualDisk
import R11FAnnulus
import R11FAudit
import R11FFrame
import R11FFrameR2
import R11FGeometry
import R11FGlue
import R11FLeaves
import R11FLeavesR2
import R11FLocal
import R11FModel
import R11FPort
import R11FRefutation
import R11FSanity
import R11FActiveModel
import R11FAudit2
import R11FBTubes
import R11FBoundaryRead
import R11FCanonical
import R11FCanonicalH5
import R11FCanonicalUse
import R11FEdgeGerm
import R11FEndpoint
import R11FFitEquiv
import R11FMarkedFit
import R11FModelFit
import R11FModelLift
import R11FOpenTube
import R11FPerimeter
import R11FReferenceGerm
import R11FReturnedInterior
import R11FTransportModel
import R11FXKept
import R11FXPerimeter
import R11FXTubes
import R11FAnnularGauge
import R11FAudit3
import R11FChartPasting
import R11FInteriorObstruction
import R11FKAscending
import R11FLevelInterior
import R11FOpenComparison
import R11FProducer
import R11FProductInterior
import R11FReferenceGauge
import R11FRegularSheetGerm
import R11FRelativeProduct
import R11FRepairedProbe
import R11FWindingGauge
import R11FXAscender
import R11FActualBracket
import R11FActualR3
import R11FAnnularProduct
import R11FAudit4
import R11FAudit4Twist
import R11FBandR3
import R11FBoundaryPhase
import R11FCalibration
import R11FCanonicalR3
import R11FClearingLimitR3
import R11FConnectingModel
import R11FFramedCanonicalR3
import R11FFramingModel
import R11FH4FramingLeaf
import R11FReferenceBeltsR3
import R11FReferencePairingR3
import R11FStatementsR3
import R11FTrapChecksR3
import R11FTwistedPerimeter
import R11FAnnularOpenPatch
import R11FAtlasLimits
import R11FAudit5
import R11FDeltaModels
import R11FDeltaR3
import R11FFixedFrameWinding
import R11FHonestR3
import R11FLocalWindow
import R11FMovedCrossingGerms
import R11FNativeSeam
import R11FOnCoreTransport
import R11FTransportedProduct
import R11FUniversalFrameR3
import R11FActualSeamScale
import R11FCanonicalExitR3
import R11FCapCrossingModel
import R11FCoreCrossingLabels
import R11FDirectCoreClock
import R11FExitPatchR3
import R11FExitReadR3
import R11FExitTestsR3
import R11FFiniteLevelHit
import R11FPointwiseExitR3
import R11FProtectedCrossings
import R11FReturnIsolation
import R11FSeamCalibration
import R11FShadowBridge
import R11FShadowBridgeModel
import R11FAudit6

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let owners : Array Name := #[
      `R11FActualDisk,`R11FAnnulus,`R11FAudit,`R11FFrame,`R11FFrameR2,
      `R11FGeometry,`R11FGlue,`R11FLeaves,`R11FLeavesR2,`R11FLocal,
      `R11FModel,`R11FPort,`R11FRefutation,`R11FSanity,`R11FActiveModel,
      `R11FAudit2,`R11FBTubes,`R11FBoundaryRead,`R11FCanonical,`R11FCanonicalH5,
      `R11FCanonicalUse,`R11FEdgeGerm,`R11FEndpoint,`R11FFitEquiv,`R11FMarkedFit,
      `R11FModelFit,`R11FModelLift,`R11FOpenTube,`R11FPerimeter,`R11FReferenceGerm,
      `R11FReturnedInterior,`R11FTransportModel,`R11FXKept,`R11FXPerimeter,`R11FXTubes,
      `R11FAnnularGauge,`R11FAudit3,`R11FChartPasting,`R11FInteriorObstruction,`R11FKAscending,
      `R11FLevelInterior,`R11FOpenComparison,`R11FProducer,`R11FProductInterior,`R11FReferenceGauge,
      `R11FRegularSheetGerm,`R11FRelativeProduct,`R11FRepairedProbe,`R11FWindingGauge,`R11FXAscender,
      `R11FActualBracket,`R11FActualR3,`R11FAnnularProduct,`R11FAudit4,`R11FAudit4Twist,
      `R11FBandR3,`R11FBoundaryPhase,`R11FCalibration,`R11FCanonicalR3,`R11FClearingLimitR3,
      `R11FConnectingModel,`R11FFramedCanonicalR3,`R11FFramingModel,`R11FH4FramingLeaf,`R11FReferenceBeltsR3,
      `R11FReferencePairingR3,`R11FStatementsR3,`R11FTrapChecksR3,`R11FTwistedPerimeter,`R11FAnnularOpenPatch,
      `R11FAtlasLimits,`R11FAudit5,`R11FDeltaModels,`R11FDeltaR3,`R11FFixedFrameWinding,
      `R11FHonestR3,`R11FLocalWindow,`R11FMovedCrossingGerms,`R11FNativeSeam,`R11FOnCoreTransport,
      `R11FTransportedProduct,`R11FUniversalFrameR3,`R11FActualSeamScale,`R11FCanonicalExitR3,`R11FCapCrossingModel,
      `R11FCoreCrossingLabels,`R11FDirectCoreClock,`R11FExitPatchR3,`R11FExitReadR3,`R11FExitTestsR3,
      `R11FFiniteLevelHit,`R11FPointwiseExitR3,`R11FProtectedCrossings,`R11FReturnIsolation,`R11FSeamCalibration,
      `R11FShadowBridge,`R11FShadowBridgeModel,`R11FAudit6]
  let mut count := 0
  for owner in owners do
    let some idx := env.header.moduleNames.idxOf? owner | throwError "Missing module {owner}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then
      throwError "Empty module {owner}"
    for name in names do
      let some ci := env.find? name | throwError "Missing owned declaration {name}"
      if name.toString.endsWith "_unsafe_rec" || ci.isUnsafe || ci.isPartial || ci.isAxiom ||
          (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Disallowed declaration {name} in {owner}"
    count := count + names.size
  liftIO <| IO.println s!"R11F WHOLE GATE CLEAN: {owners.size} MODULES, {count} DECLARATIONS"
