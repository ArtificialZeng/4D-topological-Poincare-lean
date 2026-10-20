import ActualJointCurveAvoidingBelt
import Lean
set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CurveNormalReading,`CurveAvoidingParallelBelt,`ActualJointCurveAvoidingBelt]
  -- Memoize the header projection: its getter maps over ALL module data.
  -- Recomputing it for every declaration made the first gate CPU-bound.
  let moduleNames := env.header.moduleNames
  let constants := env.constants.toList
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in constants do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom: {n}"
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0+1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"

set_option pp.universes true in
#check @Poincare4D.CurveAvoidingParallelBelt.curveNormalReadingCore_compact
#print axioms Poincare4D.CurveAvoidingParallelBelt.curveNormalReadingCore_compact


set_option pp.universes true in
#check @Poincare4D.CurveAvoidingParallelBelt.curveNormalReading_not_surjective
#print axioms Poincare4D.CurveAvoidingParallelBelt.curveNormalReading_not_surjective


set_option pp.universes true in
#check @Poincare4D.CurveAvoidingParallelBelt.exists_small_common_curve_regular_normal_value
#print axioms Poincare4D.CurveAvoidingParallelBelt.exists_small_common_curve_regular_normal_value


set_option pp.universes true in
#check @Poincare4D.CurveAvoidingParallelBelt.exists_small_curve_avoiding_parallel_belt
#print axioms Poincare4D.CurveAvoidingParallelBelt.exists_small_curve_avoiding_parallel_belt


set_option pp.universes true in
#check @Poincare4D.CurveAvoidingParallelBelt.exists_actual_ambient_curve_avoiding_belt
#print axioms Poincare4D.CurveAvoidingParallelBelt.exists_actual_ambient_curve_avoiding_belt


set_option pp.universes true in
#check @Poincare4D.CurveAvoidingParallelBelt.exists_actual_joint_curve_avoiding_belt
#print axioms Poincare4D.CurveAvoidingParallelBelt.exists_actual_joint_curve_avoiding_belt
