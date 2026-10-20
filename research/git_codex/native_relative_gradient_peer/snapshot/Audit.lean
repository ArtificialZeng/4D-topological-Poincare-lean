import ActualNativeGradientDynamics
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeRegularBackground,`NativeBackgroundFlow,`NativeNormalCharts,`ActualChartBackground,`NativeFieldModelTransport,`NativeRelativeGradientStrip,`ActualNativeGradientDynamics]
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
#check @Poincare4D.NativeRelativeCriticalSwap.exists_native_regular_background
#print axioms Poincare4D.NativeRelativeCriticalSwap.exists_native_regular_background

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.NativeRegularBackground.hasCompleteSolutionFamily
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeRegularBackground.hasCompleteSolutionFamily

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.NativeRegularBackground.exists_continuous_antitone_flow
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeRegularBackground.exists_continuous_antitone_flow

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.exists_normal_chart_of_handle_chart
#print axioms Poincare4D.NativeRelativeCriticalSwap.exists_normal_chart_of_handle_chart

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.exists_original_native_normal_chart
#print axioms Poincare4D.NativeRelativeCriticalSwap.exists_original_native_normal_chart

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.exists_original_chart_background
#print axioms Poincare4D.NativeRelativeCriticalSwap.exists_original_chart_background

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.toNativeField_toFiveField
#print axioms Poincare4D.NativeRelativeCriticalSwap.toNativeField_toFiveField

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.toFiveField_smooth
#print axioms Poincare4D.NativeRelativeCriticalSwap.toFiveField_smooth

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.toNativeField_smooth
#print axioms Poincare4D.NativeRelativeCriticalSwap.toNativeField_smooth

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.toFiveField_rate
#print axioms Poincare4D.NativeRelativeCriticalSwap.toFiveField_rate

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.toFiveField_compact
#print axioms Poincare4D.NativeRelativeCriticalSwap.toFiveField_compact

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.toNativeField_compact
#print axioms Poincare4D.NativeRelativeCriticalSwap.toNativeField_compact

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.exists_relative_gradient_strip_of_background
#print axioms Poincare4D.NativeRelativeCriticalSwap.exists_relative_gradient_strip_of_background

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.exists_original_relative_gradient_strip
#print axioms Poincare4D.NativeRelativeCriticalSwap.exists_original_relative_gradient_strip

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.original_native_five_index_eq
#print axioms Poincare4D.NativeRelativeCriticalSwap.original_native_five_index_eq

set_option pp.universes true in
#check @Poincare4D.NativeRelativeCriticalSwap.exists_original_smooth_native_gradient_dynamics
#print axioms Poincare4D.NativeRelativeCriticalSwap.exists_original_smooth_native_gradient_dynamics
