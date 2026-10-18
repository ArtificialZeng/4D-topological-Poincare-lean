import Poincare4D
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for n in #[`OpenPartialHomeomorph.restrOpen.congr_simp,
      `EdwardsKirbyPeriodization.instFactLtRealOfNat_poincare4D,
      `EdwardsKirbyPeriodization.instFactLtRealOfNat_poincare4D_3,
      `EdwardsKirbyPeriodization.SmallTorusLift.instFactLtRealOfNat_poincare4D] do
    if let some idx := env.getModuleIdxFor? n then
      logInfo m!"OWNER {n} {env.header.moduleNames[idx.toNat]!}"
    else
      logInfo m!"NOT_LOADED {n}"
