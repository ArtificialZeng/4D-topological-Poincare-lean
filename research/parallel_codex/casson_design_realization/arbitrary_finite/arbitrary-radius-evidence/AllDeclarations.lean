import ArbitraryRadiusMarkedPair
#print axioms Poincare4D.CassonDesignRealization.ArbitraryFinite.arbitraryRadiusMarkedPair
#print axioms Poincare4D.CassonDesignRealization.ArbitraryFinite.arbitraryRadiusMarkedPair_outer
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftIO do
    for m in env.header.moduleNames do
      IO.println s!"LOAD\t{m}\t{← findOLean m}"
  for (n,_) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if env.header.moduleNames[i.toNat]! == `ArbitraryRadiusMarkedPair then
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        liftIO <| IO.println s!"DECL\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{ax.toList}"
