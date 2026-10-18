import MultiCoordinateBlock
import MultiCoordinateSupportedFamily
import TwoSideDoubling
import RelativeTwoSideTorus
import IndexTwoModel
import IndexTwoConjugatedFamily
import IndexTwoTorusFamily
import IndexTwoBoundedLift
import IndexTwoDeformation
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`EdwardsKirbyMultiHandle.instCompactSpaceElemSpatial2ClosedBallOfNatReal_indexTwoConjugatedFamily, `EdwardsKirbyMultiHandle.instConnectedSpaceElemRealSide_relativeTwoSideTorus, `EdwardsKirbyMultiHandle.instFactLtRealOfNat_indexTwoBoundedLift, `EdwardsKirbyMultiHandle.instFactLtRealOfNat_indexTwoConjugatedFamily, `EdwardsKirbyMultiHandle.instFactLtRealOfNat_indexTwoModel, `EdwardsKirbyMultiHandle.instFactLtRealOfNat_indexTwoTorusFamily, `EdwardsKirbyMultiHandle.instFactLtRealOfNat_relativeTwoSideTorus]
  for (n, ci) in env.constants.toList do
    if targets.contains n then
      let owner := match env.getModuleIdxFor? n with
        | some i => env.header.moduleNames[i.toNat]!.toString
        | none => "<none>"
      let ax ← collectAxioms n
      liftIO <| IO.println ("META\t" ++ (Json.mkObj [
        ("name",toJson n.toString),("owner",toJson owner),
        ("type_expr",toJson (reprStr ci.type)),("value_expr",toJson (reprStr (ci.value? true))),
        ("level_params",toJson (ci.levelParams.map Name.toString)),
        ("axioms",toJson (ax.toList.map Name.toString))]).compress)
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
