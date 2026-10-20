import FixedCenterChartDerivative
import CoherentCornerPairChart
import ActualCoherentCornerChart
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name :=
    #[`FixedCenterChartDerivative, `CoherentCornerPairChart, `ActualCoherentCornerChart]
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
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.CornerChartFrameCoherence.normalAxis_zero
#check @Poincare4D.CornerChartFrameCoherence.normalAxis_one
#check @Poincare4D.CornerChartFrameCoherence.fixed_center_inverse_normal_derivatives
#check @Poincare4D.CornerChartFrameCoherence.HasCenteredFrameCoherentChart
#check @Poincare4D.CornerChartFrameCoherence.exists_fixed_center_coherent_germ
#check @Poincare4D.CornerChartFrameCoherence.exists_centered_frame_coherent_chart
#check @Poincare4D.CornerChartFrameCoherence.exists_actual_coherent_framed_corner_charts
#print axioms Poincare4D.CornerChartFrameCoherence.fixed_center_inverse_normal_derivatives
#print axioms Poincare4D.CornerChartFrameCoherence.exists_actual_coherent_framed_corner_charts
