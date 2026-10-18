import ActualTreeRegions
#print axioms Poincare4D.CassonDesignRealization.ArbitraryTree.actualRegions
#print axioms Poincare4D.CassonDesignRealization.ArbitraryTree.region_layer_cover
#print axioms Poincare4D.CassonDesignRealization.ArbitraryTree.quotient_rootOuter_injective
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`ActualFiniteCaps, `ActualTreeRegions]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftIO do
    for m in env.header.moduleNames do
      IO.println s!"LOAD	{m}	{← findOLean m}"
  for (n,_) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if targets.contains m then
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        liftIO <| IO.println s!"DECL	{m}	{n}	{n.isInternalDetail}	{isPrivateName n}	{ax.toList}"
