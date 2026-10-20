import ActualFiniteAplusFootCorners
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualFiniteBranchIsolation, `ActualFiniteIsolatedCharts, `ActualFiniteAplusFootCorners]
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


#print axioms Poincare4D.ActualFiniteAugmentationLocalization.otherImages_closed
#print axioms Poincare4D.ActualFiniteAugmentationLocalization.own_disjoint_other
#print axioms Poincare4D.ActualFiniteAugmentationLocalization.isolation_open
#print axioms Poincare4D.ActualFiniteAugmentationLocalization.own_subset_isolation
#print axioms Poincare4D.ActualFiniteAugmentationLocalization.enlarged_iff_selected
#print axioms Poincare4D.ActualFiniteAugmentationLocalization.enlarged_iff_selected_of_not_old
#print axioms Poincare4D.ActualFiniteAugmentationLocalization.isolatedChart
#print axioms Poincare4D.ActualFiniteAugmentationLocalization.isolatedChart_keeps_own
#print axioms Poincare4D.ActualFiniteAugmentationLocalization.isolatedChart_Aplus
#print axioms Poincare4D.ActualFiniteAugmentationLocalization.isolatedChart_Aplus_free
#print axioms Poincare4D.ActualFiniteAugmentationLocalization.isolatedChart_preserves_faces
#print axioms Poincare4D.ActualFiniteAugmentationLocalization.exists_bottom_finite_Aplus_corner_charts
#print axioms Poincare4D.ActualFiniteAugmentationLocalization.exists_top_finite_Aplus_corner_charts
