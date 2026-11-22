import H3XCleanBeltPatch
import H3XAssembly
import H3XAugmentedSlide
import H3XBandHitPartition
import H3XBandSphere
import H3XBandSphereReference
import H3XBandTopology
import H3XBookkeeping
import H3XC4Counts
import H3XC4FromSignedHits
import H3XGluedReexport
import H3XInitialSlideHits
import H3XLocalBand
import H3XMasterPort
import H3XMasterR3Audit
import H3XMiddleLeaves
import H3XMinimum
import H3XPairingInputs
import H3XPassPresentation
import H3XPassTrace
import H3XPostPass
import H3XProbeDegenerate
import H3XProbeMaster
import H3XProbeModels
import H3XProbeReflectionPlane
import H3XProbeSelectedIdent
import H3XProbeZero
import H3XProbeZeroD
import H3XR5Nonvacuity
import H3XReflectCharts
import H3XReflectMiddle
import H3XRow11Bridge
import H3XSelectedMasterPortR3
import H3XSeparatedSlideReference
import H3XSignedPassProduct
import H3XSlideBands
import H3XSlideGeneration
import H3XSlideIncidence
import H3XSlideReversal
import H3XSlideSteps
import H3XStatementsR5
import H3XTowerLeaves
import H3XTrappedMiddle
import H3XTwoHitReference
import H3XUnitPasses

open Lean Elab Command
run_cmd do
  let env ← getEnv
  for (name, _) in env.constants do
    let written := name.toString
    if (written.splitOn "H3X").length > 1 && (written.splitOn "_unsafe_rec").length > 1 then
      throwError "Forbidden recursion in {name}"
  logInfo "Owned imports share one environment with no H3X _unsafe_rec declaration"
