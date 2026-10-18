import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.MultiCoordinateSupportedFamily
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let n := `MultiCoordinateBlock.carrier.eq_1
  let some ci := env.find? n | throwError "Missing equation lemma"
  let ax ← collectAxioms n
  let owner := match env.getModuleIdxFor? n with
    | some i => env.header.moduleNames[i.toNat]!.toString
    | none => "<none>"
  liftIO <| IO.println ("META\t" ++ (Json.mkObj [("name",toJson n.toString),("owner",toJson owner),
    ("type_expr",toJson (reprStr ci.type)),("value_expr",toJson (reprStr (ci.value? true))),
    ("level_params",toJson (ci.levelParams.map Name.toString)),("axioms",toJson (ax.toList.map Name.toString)),
    ("internal",toJson n.isInternalDetail),("private",toJson (isPrivateName n))]).compress)
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
