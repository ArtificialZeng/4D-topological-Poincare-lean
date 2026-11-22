import H3XAssembly
import H3XAugmentedSlide
import H3XBandHitPartition
import H3XBandSphere
import H3XBandSphereReference
import H3XBandTopology
import H3XBookkeeping
import H3XC4Counts
import H3XC4FromSignedHits
import H3XCanonicalC4
import H3XCheckedSlideWord
import H3XCleanBeltPatch
import H3XCleanCutDisk
import H3XConnectedActiveReference
import H3XConnectedSlide
import H3XFinalR5Audit
import H3XFinalR5Port
import H3XFiniteWallTest
import H3XFramedBandRoom
import H3XFramedCapGlue
import H3XGluedReexport
import H3XInitialSlideHits
import H3XLocalBand
import H3XMarkedSlideTransport
import H3XMasterPort
import H3XMasterR3Audit
import H3XMiddleConnected
import H3XMiddleLeaves
import H3XMinimum
import H3XNativeSlideOrientation
import H3XNormalTubeRoute
import H3XPairingInputs
import H3XParallelTrackReference
import H3XPassPresentation
import H3XPassTrace
import H3XPhysicalSlideHits
import H3XPostPass
import H3XProbeDegenerate
import H3XProbeMaster
import H3XProbeModels
import H3XProbeReflectionPlane
import H3XProbeSelectedIdent
import H3XProbeZero
import H3XProbeZeroD
import H3XR5Nonvacuity
import H3XReachableSlideWord
import H3XReflectCharts
import H3XReflectMiddle
import H3XRow11Bridge
import H3XSelectedCleanPath
import H3XSelectedMasterPortR3
import H3XSeparatedSlideReference
import H3XSignedPassProduct
import H3XSlideBands
import H3XSlideEndpoints
import H3XSlideGeneration
import H3XSlideIncidence
import H3XSlideReversal
import H3XSlideSteps
import H3XStatementsR5
import H3XStatementsR5Final
import H3XSurgeryConnected
import H3XSurgeryWord
import H3XTowerLeaves
import H3XTrappedMiddle
import H3XTwoHitReference
import H3XUnitPasses

open Lean Elab Command
run_cmd do
  let env ← getEnv
  for (name, decl) in env.constants do
    let printed := name.toString
    if (printed.splitOn "H3X").length > 1 then
      if (printed.splitOn "_unsafe_rec").length > 1 || decl.isUnsafe then
        throwError "Forbidden owned declaration {name}"
  logInfo "All 67 current modules import together with no forbidden owned declaration"
