import InfiniteCorrectedBlockQuotient
#print axioms Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph
#print axioms Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.evaluation_eq_iff_generated
#print axioms Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph_window_occurrence
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`InfiniteCorrectedBlockCover, `InfiniteCorrectedBlockRelation, `InfiniteCorrectedBlockQuotient]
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
