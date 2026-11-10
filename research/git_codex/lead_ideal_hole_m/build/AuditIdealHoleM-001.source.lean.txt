import HoleAmbientConeChart
import HoleAnchorProperties
import HoleApex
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
import HoleChartRadius
import HoleChartTransport
import HoleCollarScale
import HoleCollarSides
import HoleCompactFactor
import HoleConeAmbient
import HoleConeChartAssembly
import HoleConeTransport
import HoleCoreParam
import HoleDirectionRel
import HoleFaceBase
import HoleFaceExtension
import HoleFibreCoordinates
import HoleFibreFormula
import HoleFibreObstruction
import HoleFibreRadius
import HoleMGeometry
import HoleModRadius
import HoleModelOpenStar
import HolePlacedSets
import HolePlanarAnchor
import HolePlanarCollar
import HolePlanarFlow
import HolePlanarFlowLaws
import HolePolarLaws
import HoleProfileLift
import HoleQuotientBase
import HoleQuotientTools
import HoleRadialHeight
import HoleRayCoordinates
import HoleRayParam
import HoleRayParamPlaced
import HoleRoundCone
import HoleRoundGeometry
import HoleSmallLevel
import HoleStarHoleImage
import HoleStarMap
import HoleStarModel
import HoleStarOpenImage
import HoleStarResolution
import HoleStarSaturated
import HoleStarValue
import HoleStripLocal
import HoleTubeGauge
import HoleTubeLift
import HoleTubeOpen
import HoleTubeRays
import HoleTubeStrip
import IdealHoleM
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`HoleAmbientConeChart, `HoleAnchorProperties, `HoleApex, `HoleBodyCompact, `HoleBoundaryFibre, `HoleBundleBody, `HoleBundleChart, `HoleBundleCompact, `HoleBundleCone, `HoleBundleFlow, `HoleBundleGauge, `HoleBundleRadial, `HoleBundleStar, `HoleChartRadius, `HoleChartTransport, `HoleCollarScale, `HoleCollarSides, `HoleCompactFactor, `HoleConeAmbient, `HoleConeChartAssembly, `HoleConeTransport, `HoleCoreParam, `HoleDirectionRel, `HoleFaceBase, `HoleFaceExtension, `HoleFibreCoordinates, `HoleFibreFormula, `HoleFibreObstruction, `HoleFibreRadius, `HoleMGeometry, `HoleModRadius, `HoleModelOpenStar, `HolePlacedSets, `HolePlanarAnchor, `HolePlanarCollar, `HolePlanarFlow, `HolePlanarFlowLaws, `HolePolarLaws, `HoleProfileLift, `HoleQuotientBase, `HoleQuotientTools, `HoleRadialHeight, `HoleRayCoordinates, `HoleRayParam, `HoleRayParamPlaced, `HoleRoundCone, `HoleRoundGeometry, `HoleSmallLevel, `HoleStarHoleImage, `HoleStarMap, `HoleStarModel, `HoleStarOpenImage, `HoleStarResolution, `HoleStarSaturated, `HoleStarValue, `HoleStripLocal, `HoleTubeGauge, `HoleTubeLift, `HoleTubeOpen, `HoleTubeRays, `HoleTubeStrip, `IdealHoleM]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let ownedNames : Array Name := Id.run do
    let mut acc : Array Name := #[]
    for i in [0:env.header.moduleNames.size] do
      if owned.contains env.header.moduleNames[i]! then
        acc := acc ++ env.header.moduleData[i]!.constNames
    return acc
  for m in owned do
    unless env.header.moduleNames.contains m do throwError "Missing owned module {m}"
  if ownedNames.isEmpty then throwError "Empty owned enumeration"
  for n in ownedNames do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom then throwError "Owned axiom: {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do
      throwError "Nonstandard axioms for {n}: {axs}"
  let target := `Poincare4D.IdealDesign.idealHoleMTarget
  let proof := `Poincare4D.IdealDesign.idealHoleM_holds
  let some idx := env.getModuleIdxFor? target | throwError "Missing frozen target"
  unless env.header.moduleNames[idx.toNat]! == `IdealStepThreeTarget do
    throwError "Frozen target owner changed"
  let some ci := env.find? proof | throwError "Missing frozen proof"
  unless ci.type == mkConst target do throwError "Proof does not have exactly the frozen target type"
  unless ownedNames.contains proof do throwError "Owned enumeration misses frozen proof"
  let some pidx := env.getModuleIdxFor? proof | throwError "Missing proof owner"
  unless env.header.moduleNames[pidx.toNat]! == `IdealHoleM do throwError "Wrong proof owner"
  for (n,m) in #[
      (`Poincare4D.IdealDesign.HoleModRel, `IdealHoleConeTarget),
      (`Poincare4D.IdealDesign.IsHoleModQuotient, `IdealHoleConeTarget),
      (`Poincare4D.StarLikeSubtype.starLikeEmbed_holds, `StarLikeEmbed),
      (`Poincare4D.StarLikeSubtype.starLikeSubtype_holds, `StarLikeSubtype)] do
    let some i := env.getModuleIdxFor? n | throwError "Missing consumed supplier {n}"
    unless env.header.moduleNames[i.toNat]! == m do throwError "Replaced supplier {n}"
  liftIO <| IO.println s!"OWNED_MODULES\t{owned.size}"
  liftIO <| IO.println s!"OWNED_CONSTANTS\t{ownedNames.size}"
  liftIO <| IO.println "IDEAL_HOLE_M_EXACT_FROZEN_TYPE_OWNED_STD3_PASS"

#print axioms Poincare4D.IdealDesign.idealHoleM_holds
