import ActualTransverseCornerChart
import Lean
set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualPairedNormalProjection,`ActualTransverseCornerChart]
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


#check @Poincare4D.ActualTransverseSphereCornerChart.wholeTube_isInteriorPoint
#print axioms Poincare4D.ActualTransverseSphereCornerChart.wholeTube_isInteriorPoint


#check @Poincare4D.ActualTransverseSphereCornerChart.ambientNormal_eq_iff_mem_slice
#print axioms Poincare4D.ActualTransverseSphereCornerChart.ambientNormal_eq_iff_mem_slice


#check @Poincare4D.ActualTransverseSphereCornerChart.ambientNormal_derivative_eq_zero_iff
#print axioms Poincare4D.ActualTransverseSphereCornerChart.ambientNormal_derivative_eq_zero_iff


#check @Poincare4D.ActualTransverseSphereCornerChart.ambientNormal_ker_eq_slice_range
#print axioms Poincare4D.ActualTransverseSphereCornerChart.ambientNormal_ker_eq_slice_range


#check @Poincare4D.ActualTransverseSphereCornerChart.pairedNormal_derivative_invertible
#print axioms Poincare4D.ActualTransverseSphereCornerChart.pairedNormal_derivative_invertible


#check @Poincare4D.ActualTransverseSphereCornerChart.exists_smooth_ift_chart
#print axioms Poincare4D.ActualTransverseSphereCornerChart.exists_smooth_ift_chart


#check @Poincare4D.ActualTransverseSphereCornerChart.exists_normal_product_ift_chart
#print axioms Poincare4D.ActualTransverseSphereCornerChart.exists_normal_product_ift_chart


#check @Poincare4D.ActualTransverseSphereCornerChart.ActualCornerChart
#print axioms Poincare4D.ActualTransverseSphereCornerChart.ActualCornerChart


#check @Poincare4D.ActualTransverseSphereCornerChart.exists_actual_corner_chart
#print axioms Poincare4D.ActualTransverseSphereCornerChart.exists_actual_corner_chart


#check @Poincare4D.ActualTransverseSphereCornerChart.exists_actual_band_corner_chart
#print axioms Poincare4D.ActualTransverseSphereCornerChart.exists_actual_band_corner_chart
