import ClassifyingBundles.NumerableBundle
#check IsTrivial.of_contractibleSpace
#check Bundle.IsTrivial
#check Set.Finite.sigma
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for n in #[`Set.Finite.sigma, `ContinuousMap.subtypeVal, `Set.Nonempty.forall_const] do
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"ORIGIN {n} {env.header.moduleNames[i.toNat]!}"
