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

namespace ClosureSweep
open Lean Elab Command

/-- Follow every type and theorem/definition/opaque value, including generated auxiliaries. -/
def checkRoots (roots : Array Name) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let moduleNames := env.header.moduleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut cache : Std.HashMap Name (Array Name) := {}
  let mut failures : Nat := 0
  for root in roots do
    let mut queue := #[root]
    let mut scheduled := ({} : Std.HashSet Name).insert root
    let mut parents : Std.HashMap Name Name := {}
    let mut unknown : Array Json := #[]
    let mut index := 0
    while index < queue.size do
      let name := queue[index]!
      index := index + 1
      let some info := env.find? name | do
        let mut path := #[name]
        let mut cursor := name
        while let some parent := parents[cursor]? do
          path := path.push parent
          cursor := parent
        let referringModule := parents[name]?.bind fun parent =>
          (env.getModuleIdxFor? parent).map fun idx => moduleNames[idx.toNat]!.toString
        unknown := unknown.push <| Json.mkObj [
          ("name", toJson name.toString),
          ("referring_module", toJson referringModule),
          ("path", toJson (path.reverse.map Name.toString))]
        continue
      let deps ← match cache[name]? with
        | some deps => pure deps
        | none => do
          let deps := info.getUsedConstantsAsSet.toArray
          cache := cache.insert name deps
          pure deps
      for dep in deps do
        if !scheduled.contains dep then
          scheduled := scheduled.insert dep
          parents := parents.insert dep name
          queue := queue.push dep
    let (axioms, axiomsOK) ← try
        let names ← collectAxioms root
        pure (Json.mkObj [("names", toJson (names.map Name.toString))], names.all allowed.contains)
      catch ex => pure (Json.mkObj [("error", toJson (← ex.toMessageData.toString))], false)
    let passed := unknown.isEmpty && axiomsOK
    if !passed then failures := failures + 1
    let owner := (env.getModuleIdxFor? root).map fun idx => moduleNames[idx.toNat]!.toString
    IO.println <| (Json.mkObj [
      ("root", toJson root.toString), ("owner_module", toJson owner),
      ("constants_visited", toJson scheduled.size),
      ("unknown", toJson unknown), ("collectAxioms", axioms),
      ("status", toJson (if passed then "PASS" else "FAIL"))]).compress
    (← IO.getStdout).flush
  if failures > 0 then throwError "Closure sweep failed for {failures} roots"

end ClosureSweep

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let all : Array Name := #[
  `Poincare4D.IdealDesign.idealHoleM_holds
  ]
  for r in all do
    IO.println s!"RESOLVE\t{r}\t{(env.setExporting false).contains r}"
  ClosureSweep.checkRoots (all.filter (env.setExporting false).contains)
