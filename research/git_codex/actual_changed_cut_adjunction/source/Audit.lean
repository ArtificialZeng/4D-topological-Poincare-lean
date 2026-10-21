import ActualChangedCutMarkedHomeomorph
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[ `ActualChangedCutSeams, `ActualChangedCutFreeLabels, `ActualChangedCutQuotient, `ActualChangedCutMarkedHomeomorph ]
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


#print axioms Poincare4D.ActualChangedCutAdjunction.full_foot_mem_old_frontier
#print axioms Poincare4D.ActualChangedCutAdjunction.original_bottom_old_frontier_iff_feet
#print axioms Poincare4D.ActualChangedCutAdjunction.original_top_old_frontier_iff_feet
#print axioms Poincare4D.ActualChangedCutAdjunction.original_bottom_free_mem_retained_iff_feet
#print axioms Poincare4D.ActualChangedCutAdjunction.original_top_free_mem_retained_iff_feet
#print axioms Poincare4D.ActualChangedCutAdjunction.FreeDomain
#print axioms Poincare4D.ActualChangedCutAdjunction.freeDomainCompact
#print axioms Poincare4D.ActualChangedCutAdjunction.labelsIntoWhole_injective
#print axioms Poincare4D.ActualChangedCutAdjunction.freeMap_injective
#print axioms Poincare4D.ActualChangedCutAdjunction.continuous_freeMap
#print axioms Poincare4D.ActualChangedCutAdjunction.freeMap_mem_retained_iff
#print axioms Poincare4D.ActualChangedCutAdjunction.range_freeMap
#print axioms Poincare4D.ActualChangedCutAdjunction.freeLabelsCompact
#print axioms Poincare4D.ActualChangedCutAdjunction.retainedCutCompact
#print axioms Poincare4D.ActualChangedCutAdjunction.seam_image_eq
#print axioms Poincare4D.ActualChangedCutAdjunction.seamRelation
#print axioms Poincare4D.ActualChangedCutAdjunction.seam_eqvGen_iff
#print axioms Poincare4D.ActualChangedCutAdjunction.changedSourceCompact
#print axioms Poincare4D.ActualChangedCutAdjunction.continuous_changedComparison
#print axioms Poincare4D.ActualChangedCutAdjunction.isClosedMap_changedComparison
#print axioms Poincare4D.ActualChangedCutAdjunction.range_changedComparison
#print axioms Poincare4D.ActualChangedCutAdjunction.changedCutHomeomorph
#print axioms Poincare4D.ActualChangedCutAdjunction.changedCutHomeomorph_mk_val
#print axioms Poincare4D.ActualChangedCutAdjunction.changedCutHomeomorph_old
#print axioms Poincare4D.ActualChangedCutAdjunction.changedCutHomeomorph_free
#print axioms Poincare4D.ActualChangedCutAdjunction.bottomMarkedSource
#print axioms Poincare4D.ActualChangedCutAdjunction.topMarkedSource
#print axioms Poincare4D.ActualChangedCutAdjunction.bottomMarkedSource_iff_actual
#print axioms Poincare4D.ActualChangedCutAdjunction.topMarkedSource_iff_actual
#print axioms Poincare4D.ActualChangedCutAdjunction.bottomMarkedQuotient
#print axioms Poincare4D.ActualChangedCutAdjunction.topMarkedQuotient
#print axioms Poincare4D.ActualChangedCutAdjunction.bottomMarkedQuotient_iff_actual
#print axioms Poincare4D.ActualChangedCutAdjunction.topMarkedQuotient_iff_actual
#print axioms Poincare4D.ActualChangedCutAdjunction.exists_actual_changed_cut_marked_homeomorph
