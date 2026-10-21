import ActualShellMarkedBoundary
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[ `ActualShellLocalCharts, `ActualShellBoundary, `ActualShellMarkedBoundary ]
  let moduleNames := env.header.moduleNames
  let constants := env.constants.toList
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in constants do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom declaration: {n}"
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"


#print axioms Poincare4D.ActualProperNextStage.outer_frontier_avoids_inner
#print axioms Poincare4D.ActualProperNextStage.inner_frontier_mem_outer_interior
#print axioms Poincare4D.ActualProperNextStage.outer_shell_iff
#print axioms Poincare4D.ActualProperNextStage.inner_shell_iff
#print axioms Poincare4D.ActualProperNextStage.outer_shell_real_chart
#print axioms Poincare4D.ActualProperNextStage.outer_shell_bottom_chart
#print axioms Poincare4D.ActualProperNextStage.outer_shell_top_chart
#print axioms Poincare4D.ActualProperNextStage.inner_shell_real_chart
#print axioms Poincare4D.ActualProperNextStage.inner_shell_bottom_chart
#print axioms Poincare4D.ActualProperNextStage.inner_shell_top_chart
#print axioms Poincare4D.ActualProperNextStage.actual_shell_interior
#print axioms Poincare4D.ActualProperNextStage.actual_shell_frontier
#print axioms Poincare4D.ActualProperNextStage.actual_shell_boundaries_disjoint
#print axioms Poincare4D.ActualProperNextStage.actual_adjacent_shell_pair_atlas
#print axioms Poincare4D.ActualProperNextStage.shellBoundaryComparison
#print axioms Poincare4D.ActualProperNextStage.shellBoundaryComparison_continuous
#print axioms Poincare4D.ActualProperNextStage.shellBoundaryComparison_bijective
#print axioms Poincare4D.ActualProperNextStage.shellBoundaryHomeomorph
#print axioms Poincare4D.ActualProperNextStage.shellBoundaryHomeomorph_inl_val
#print axioms Poincare4D.ActualProperNextStage.shellBoundaryHomeomorph_inr_val
#print axioms Poincare4D.ActualProperNextStage.ShellBoundarySource
#print axioms Poincare4D.ActualProperNextStage.shellBottomMarked
#print axioms Poincare4D.ActualProperNextStage.shellTopMarked
#print axioms Poincare4D.ActualProperNextStage.shellMarkedBoundaryHomeomorph
#print axioms Poincare4D.ActualProperNextStage.shellMarkedBoundaryHomeomorph_outer_mk
#print axioms Poincare4D.ActualProperNextStage.shellMarkedBoundaryHomeomorph_inner_mk
#print axioms Poincare4D.ActualProperNextStage.shellBottomMarked_iff_actual
#print axioms Poincare4D.ActualProperNextStage.shellTopMarked_iff_actual
#print axioms Poincare4D.ActualProperNextStage.exists_actual_full_shell_marked_boundary
