import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.HandleConjugatedFamily
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n, ci) in env.constants.toList do
    if n.toString.startsWith "EdwardsKirbyRelativeHandle.inst" &&
        (n.toString.startsWith "EdwardsKirbyRelativeHandle.instFactLtRealOfNat" ||
         n.toString.startsWith "EdwardsKirbyRelativeHandle.instCompactSpaceElemSpatialClosedBallOfNatReal" ||
         n.toString.startsWith "EdwardsKirbyRelativeHandle.instConnectedSpaceElemRealSide") then
      let owner := match env.getModuleIdxFor? n with
        | some i => env.header.moduleNames[i.toNat]!.toString
        | none => "<none>"
      let ax ← collectAxioms n
      let j := Json.mkObj [("name", toJson n.toString), ("owner", toJson owner),
        ("type_expr", toJson (reprStr ci.type)),
        ("value_expr", toJson (reprStr (ci.value? true))),
        ("level_params", toJson (ci.levelParams.map Name.toString)),
        ("axioms", toJson (ax.toList.map Name.toString))]
      liftIO <| IO.println ("INSTANCE\t" ++ j.compress)
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
