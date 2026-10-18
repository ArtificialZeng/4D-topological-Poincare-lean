import Poincare4D
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array String := #["Poincare4D.CassonDesignRealization.ArbitraryTree.Windows.collapse", "Poincare4D.CassonDesignRealization.ArbitraryTree.Windows.piece", "Poincare4D.CassonDesignRealization.ArbitraryTree.nodeEmbedding", "Poincare4D.CassonGeometricControl.firstChildPath", "Poincare4D.FiniteActualTower.Boundary.physicalBoundary", "Poincare4D.FiniteActualTower.Linear.presentation", "Poincare4D.FiniteBranchingPlumbingTower.physicalBoundary", "Poincare4D.FiniteBranchingPlumbingTower.presentation", "Poincare4D.FiniteKinkCoreTower.stage", "Poincare4D.FiniteKinkFundamentalGroup.freeGroupEquivPinched", "Poincare4D.FiniteKinkFundamentalGroup.pinchedBasedLoop", "Poincare4D.FinitePinchedNullity.collapse", "PunctureSmoothing.Microbundle.composeBase", "PunctureSmoothing.Microbundle.composeRepresentatives", "_private.Poincare4D.AlternatingShrinking.0.Poincare4D.AlternatingShrinking.stages", "_private.Poincare4D.RelativeSphereShrinking.0.Poincare4D.RelativeSphereShrinking.stages"]
  for (n, ci) in env.constants.toList do
    if targets.contains n.toString then
      let i := env.getModuleIdxFor? n |>.get!
      let ax ← collectAxioms n
      liftIO <| IO.println ("META\t" ++ (Json.mkObj [
        ("name",toJson n.toString),("owner",toJson env.header.moduleNames[i.toNat]!.toString),
        ("unsafe",toJson ci.isUnsafe),("partial",toJson ci.isPartial),
        ("implemented_by",toJson ((Lean.Compiler.getImplementedBy? env n).map Name.toString)),
        ("type_expr",toJson (reprStr ci.type)),("value_expr",toJson (reprStr (ci.value? true))),
        ("axioms",toJson (ax.toList.map Name.toString))]).compress)
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
