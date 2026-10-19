import GeneralSuspensionCompleteness
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`JointParameterDerivative, `GeneralComparisonSuspension,
    `GeneralSuspensionCompleteness]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if owned.contains env.header.moduleNames[idx.toNat]! then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom: {n}"
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{n}\t{axs}"
  if count < 30 then throwError "Expected the full suspension structure and producer, found {count}"
  liftIO <| IO.println s!"COUNT\t{count}"

set_option pp.universes true in
#check @Poincare4D.NativeJointSuspension.parameterDerivative_smooth
set_option pp.universes true in
#check @Poincare4D.NativeJointSuspension.parameterDerivative_hasDerivAt
set_option pp.universes true in
#check @Poincare4D.NativeJointSuspension.exists_general_comparison_suspension
set_option pp.universes true in
#check @Poincare4D.NativeJointSuspension.GeneralComparisonSuspension.hasProductCompleteSolutionFamily

#print axioms Poincare4D.NativeJointSuspension.exists_general_comparison_suspension
#print axioms Poincare4D.NativeJointSuspension.GeneralComparisonSuspension.hasProductCompleteSolutionFamily
