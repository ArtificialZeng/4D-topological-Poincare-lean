import Poincare4D
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`EdwardsKirbyIndexThree.instCompactSpaceElemRealClosedBallOfNat_poincare4D, `EdwardsKirbyIndexThree.instCompactSpaceElemRealClosedBallOfNat_poincare4D_1, `EdwardsKirbyIndexThree.instConnectedSpaceElemRealSide, `EdwardsKirbyIndexThree.instFactLtRealOfNat_poincare4D, `EdwardsKirbyIndexThree.instFactLtRealOfNat_poincare4D_1, `EdwardsKirbyIndexThree.instFactLtRealOfNat_poincare4D_2, `EdwardsKirbyIndexThree.instFactLtRealOfNat_poincare4D_3, `EdwardsKirbyTopHandle.instCompactSpaceElemE4Q4, `EdwardsKirbyTopHandle.instNonemptyElemE4Q4, `EdwardsKirbyTopHandle.instNonemptyEmb4Top, `MultiCoordinateBlock.carrier.eq_1]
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
        ("internal",toJson n.isInternalDetail),("private",toJson (isPrivateName n)),
        ("axioms",toJson (ax.toList.map Name.toString))]).compress)
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
