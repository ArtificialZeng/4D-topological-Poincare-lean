import ActualThreeStrataHandles
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`CriticalDescentObstruction, `CappedHalfHandles, `BentHalfHandle, `BoundaryMorseHalves, `ActualThreeStrataHandles]
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        liftIO <| IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}"
