import HoleAmbientConeChart
import HoleAnchorProperties
import HoleBodyCompact
import HoleBoundaryFibre
import HoleBundleBody
import HoleBundleChart
import HoleBundleCompact
import HoleBundleCone
import HoleBundleFlow
import HoleBundleGauge
import HoleBundleRadial
import HoleBundleStar
import HoleChartTransport
import HoleCollarScale
import HoleCollarSides
import HoleConeAmbient
import HoleCoreParam
import HoleFibreCoordinates
import HoleFibreFormula
import HoleFibreObstruction
import HolePlacedSets
import HolePlanarAnchor
import HolePlanarCollar
import HolePlanarFlow
import HolePlanarFlowLaws
import HoleProfileLift
import HoleRadialHeight
import HoleRayCoordinates
import HoleRayParam
import HoleRayParamPlaced
import HoleRoundCone
import HoleRoundGeometry
import HoleStarModel
import HoleStripLocal
import HoleTubeGauge
import HoleTubeLift
import HoleTubeOpen
import HoleTubeRays
import HoleTubeStrip
import HoleConeTransport
import IdealStepThreeTarget
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`HoleAmbientConeChart, `HoleAnchorProperties, `HoleBodyCompact, `HoleBoundaryFibre, `HoleBundleBody, `HoleBundleChart, `HoleBundleCompact, `HoleBundleCone, `HoleBundleFlow, `HoleBundleGauge, `HoleBundleRadial, `HoleBundleStar, `HoleChartTransport, `HoleCollarScale, `HoleCollarSides, `HoleConeAmbient, `HoleCoreParam, `HoleFibreCoordinates, `HoleFibreFormula, `HoleFibreObstruction, `HolePlacedSets, `HolePlanarAnchor, `HolePlanarCollar, `HolePlanarFlow, `HolePlanarFlowLaws, `HoleProfileLift, `HoleRadialHeight, `HoleRayCoordinates, `HoleRayParam, `HoleRayParamPlaced, `HoleRoundCone, `HoleRoundGeometry, `HoleStarModel, `HoleStripLocal, `HoleTubeGauge, `HoleTubeLift, `HoleTubeOpen, `HoleTubeRays, `HoleTubeStrip, `HoleConeTransport]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let ownedNames : Array Name := Id.run do
    let mut acc : Array Name := #[]
    for i in [0:env.header.moduleNames.size] do
      if owned.contains env.header.moduleNames[i]! then
        acc := acc ++ env.header.moduleData[i]!.constNames
    return acc
  if ownedNames.isEmpty then throwError "Owned enumeration is empty"
  for n in ownedNames do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom then throwError "Owned axiom: {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do
      throwError "Nonstandard axioms for {n}: {axs}"
  for n in #[`Poincare4D.IdealDesign.HoleParam.ambient_bundle_neighbourhood,
      `Poincare4D.IdealDesign.HoleParam.bundleConeHomeomorph,
      `Poincare4D.IdealDesign.HoleParam.ambient_cone_homeomorph,
      `Poincare4D.IdealDesign.HoleParam.bundleHole_iff_height,
      `Poincare4D.IdealDesign.HoleParam.radius_holeRay_model,
      `Poincare4D.IdealDesign.HoleParam.placed_holeRay] do
    unless ownedNames.contains n do throwError "Missing audited result {n}"
  let frozen := `Poincare4D.IdealDesign.idealHoleMTarget
  let some idx := env.getModuleIdxFor? frozen | throwError "Missing frozen target"
  unless env.header.moduleNames[idx.toNat]! == `IdealStepThreeTarget do
    throwError "Frozen target module changed"
  liftIO <| IO.println s!"OWNED_CONSTANTS\t{ownedNames.size}"
  liftIO <| IO.println "HOLE_CONE_AMBIENT_OWNED_STD3_PASS"
