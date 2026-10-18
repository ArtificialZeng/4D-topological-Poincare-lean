import GeometryFoundations
import Applications
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`CompactImmersion, `FiniteRegularFiber, `RelativeSmoothGerm, `CompactSelfIntersections, `CompactRegularStability, `CoincidenceStability, `CountableImageAvoidance, `CompactTripleAvoidance, `SelfCoincidenceStability, `ProperSelfIntersections, `RelativeSelfSeparation, `Applications, `GeometryFoundations]
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m && !n.isInternalDetail && !isPrivateName n then
        liftIO <| IO.println s!"PUBLIC\t{m}\t{n}"
