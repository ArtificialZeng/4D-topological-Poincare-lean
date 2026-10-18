import AmbientCellSelection

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftIO do
    for m in env.header.moduleNames do
      IO.println s!"LOAD\t{m}\t{← findOLean m}"
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if env.header.moduleNames[i.toNat]! == `AmbientCellSelection then
        if ci.isAxiom || ci.isUnsafe || ci.isPartial then
          throwError "Own unsafe/partial/axiom {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "implemented_by {n}"
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do
          throwError "Unexpected axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
