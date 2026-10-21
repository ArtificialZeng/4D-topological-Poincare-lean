import ActualOriginalWholeFreeFrontier
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[ `WholeFreeFrontierEscape, `ActualWholeFreeFrontierNecessary, `ActualBottomWholeFreeFrontier, `ActualTopWholeFreeFrontier, `ActualOriginalWholeFreeFrontier ]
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


#print axioms Poincare4D.ActualWholeHandleFreeFrontier.frontier_of_chart_escape
#print axioms Poincare4D.ActualWholeHandleFreeFrontier.escapePath
#print axioms Poincare4D.ActualWholeHandleFreeFrontier.escapePath_zero
#print axioms Poincare4D.ActualWholeHandleFreeFrontier.escapePath_axis
#print axioms Poincare4D.ActualWholeHandleFreeFrontier.escapePath_not_box
#print axioms Poincare4D.ActualWholeHandleFreeFrontier.frontier_of_box_control
#print axioms Poincare4D.ActualWholeHandleFreeFrontier.original_bottom_frontier_normal_or_roof
#print axioms Poincare4D.ActualWholeHandleFreeFrontier.original_top_frontier_normal_or_roof
#print axioms Poincare4D.ActualWholeHandleFreeFrontier.bottom_normal_or_roof_mem_frontier
#print axioms Poincare4D.ActualWholeHandleFreeFrontier.top_normal_or_roof_mem_frontier
#print axioms Poincare4D.ActualWholeHandleFreeFrontier.original_bottom_whole_frontier_iff
#print axioms Poincare4D.ActualWholeHandleFreeFrontier.original_bottom_frontier_inter_whole
#print axioms Poincare4D.ActualWholeHandleFreeFrontier.original_bottom_physical_frontier_inter_whole
#print axioms Poincare4D.ActualWholeHandleFreeFrontier.original_bottom_whole_misses_opposite
#print axioms Poincare4D.ActualWholeHandleFreeFrontier.original_top_whole_frontier_iff
#print axioms Poincare4D.ActualWholeHandleFreeFrontier.original_top_frontier_inter_whole
#print axioms Poincare4D.ActualWholeHandleFreeFrontier.original_top_physical_frontier_inter_whole
#print axioms Poincare4D.ActualWholeHandleFreeFrontier.original_top_whole_misses_opposite
