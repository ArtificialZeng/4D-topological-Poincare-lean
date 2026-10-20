import OriginalPhysicalStageRefinement
import Lean

set_option maxHeartbeats 8000000
set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`FinitePhysicalLocalCharts, `FiniteSelectedFootPhysicalCorners, `OriginalStageDerivativeSigns, `OriginalPhysicalStageRefinement]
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


#print axioms Poincare4D.ActualPhysicalStageRefinement.bottomWholeFoot_spec

#print axioms Poincare4D.ActualPhysicalStageRefinement.topWholeFoot_spec

#print axioms Poincare4D.ActualPhysicalStageRefinement.bottomWholeFoot_physical_corner

#print axioms Poincare4D.ActualPhysicalStageRefinement.topWholeFoot_physical_corner

#print axioms Poincare4D.ActualPhysicalStageRefinement.bottomFreeInteriorCharts

#print axioms Poincare4D.ActualPhysicalStageRefinement.topFreeInteriorCharts

#print axioms Poincare4D.ActualPhysicalStageRefinement.bottomFreeZeroCharts

#print axioms Poincare4D.ActualPhysicalStageRefinement.topFreeZeroCharts

#print axioms Poincare4D.ActualPhysicalStageRefinement.bottomFreeWholeNeighborhood

#print axioms Poincare4D.ActualPhysicalStageRefinement.topFreeWholeNeighborhood

#print axioms Poincare4D.ActualPhysicalStageRefinement.bottomStageDerivativeSigns

#print axioms Poincare4D.ActualPhysicalStageRefinement.topStageDerivativeSigns

#print axioms Poincare4D.ActualPhysicalStageRefinement.physicalRefinement

#print axioms Poincare4D.ActualPhysicalStageRefinement.Aphys_subset_original

#print axioms Poincare4D.ActualPhysicalStageRefinement.Aphys_bottom_trace

#print axioms Poincare4D.ActualPhysicalStageRefinement.Aphys_top_trace

#print axioms Poincare4D.ActualPhysicalStageRefinement.Aphys_bottom_uniform_connectivity

#print axioms Poincare4D.ActualPhysicalStageRefinement.Aphys_top_uniform_connectivity

#print axioms Poincare4D.ActualPhysicalStageRefinement.stageBottomFoot_whole

#print axioms Poincare4D.ActualPhysicalStageRefinement.stageTopFoot_whole

#print axioms Poincare4D.ActualPhysicalStageRefinement.stageBottomFoot_physical

#print axioms Poincare4D.ActualPhysicalStageRefinement.stageTopFoot_physical

#print axioms Poincare4D.ActualPhysicalStageRefinement.stageBottomFoot_physical_corner

#print axioms Poincare4D.ActualPhysicalStageRefinement.stageTopFoot_physical_corner

#print axioms Poincare4D.ActualPhysicalStageRefinement.physical_stage_control

#print axioms Poincare4D.ActualPhysicalStageRefinement.exists_original_physical_stage_refinement

#print axioms Poincare4D.ActualPhysicalStageRefinement.stageBottomFreeInteriorCharts

#print axioms Poincare4D.ActualPhysicalStageRefinement.stageTopFreeInteriorCharts

#print axioms Poincare4D.ActualPhysicalStageRefinement.stageBottomFreeZeroCharts

#print axioms Poincare4D.ActualPhysicalStageRefinement.stageTopFreeZeroCharts

#print axioms Poincare4D.ActualPhysicalStageRefinement.stageBottomFreeWholeNeighborhood

#print axioms Poincare4D.ActualPhysicalStageRefinement.stageTopFreeWholeNeighborhood
