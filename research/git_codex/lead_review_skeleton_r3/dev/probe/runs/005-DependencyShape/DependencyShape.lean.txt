import Section10SkeletonR3
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for n in #[`Poincare4D.Section10SkeletonR3.ControlledPlacementTargetR3,
      `Poincare4D.CollarEndpoint.ofCommonQuotient,
      `Poincare4D.PlacementContractR2.sourceTheorem51Target] do
    if (env.find? n).isSome then throwError "Unexpected main-only import {n}"
    logInfo m!"NOT_IN_MAIN_ONLY {n}"
  let pass := `Poincare4D.Section10SkeletonR3.PassNormalizationR3
  for n in #[`Poincare4D.Section10SkeletonR3.RemainingGeometryR3.towers,
      `Poincare4D.Section10SkeletonR3.RequestFamilyR3] do
    let some ci := env.find? n | throwError "Missing {n}"
    if ci.type.getUsedConstants.contains pass then throwError "Unexpected pass index {n}"
    logInfo m!"NO_PASS_INDEX {n}: {ci.type}"
