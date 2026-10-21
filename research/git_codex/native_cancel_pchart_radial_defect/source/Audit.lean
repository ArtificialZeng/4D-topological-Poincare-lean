import NativePChartRadialDefect
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`NativePChartRadialDefectTarget,`NativePChartRadialDefect]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut total := 0
  for moduleName in owned do
    let mut count := 0
    for (n,ci) in env.constants.toList do
      if let some idx := env.getModuleIdxFor? n then
        if env.header.moduleNames[idx.toNat]! == moduleName then
          let axs ← collectAxioms n
          unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
          if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
            throwError "Forbidden owned declaration {n}"
          count := count+1
          liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    if count == 0 then throwError "Empty owned module {moduleName}"
    total := total+count
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{count}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "RADIAL_DEFECT_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
namespace Poincare4D.NativeRelativeCriticalSwap.NativePChartRadialDefectExamples
open NativePChartRadialDefect

theorem exact_target_example : radialDefectTarget := radialDefectTarget_holds

/-- Actual curve crossing the origin: no nonzero-point premise is available. -/
theorem actual_origin_crossing_example (e v : Fin 5 → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => radialDefect e ((t-s) • v)) 0 s := by
  have hy : HasDerivAt (fun t : ℝ => (t-s) • v) v s := by
    simpa using ((hasDerivAt_id s).sub_const s).smul_const v
  exact hasDerivAt_radialDefect_at_zero e hy (by simp)
end Poincare4D.NativeRelativeCriticalSwap.NativePChartRadialDefectExamples
end

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  for n in #[
    `Poincare4D.NativeRelativeCriticalSwap.NativePChartRadialDefectExamples.exact_target_example,
    `Poincare4D.NativeRelativeCriticalSwap.NativePChartRadialDefectExamples.actual_origin_crossing_example] do
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Bad example {n}: {axs}"
    let some ci := env.find? n | throwError "Missing exact example {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden exact example {n}"
    liftIO <| IO.println s!"EXAMPLE_STD3_SAFETY\t{n}\t{axs}"
  liftIO <| IO.println "RADIAL_DEFECT_EXACT_TARGET_AND_ORIGIN_EXAMPLES_PASS"

#check @Poincare4D.NativeRelativeCriticalSwap.NativePChartRadialDefect.hasDerivAt_radialDefect
#check @Poincare4D.NativeRelativeCriticalSwap.NativePChartRadialDefect.hasDerivAt_radialDefect_at_zero
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativePChartRadialDefect.radialDefectTarget_holds
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativePChartRadialDefectExamples.actual_origin_crossing_example
