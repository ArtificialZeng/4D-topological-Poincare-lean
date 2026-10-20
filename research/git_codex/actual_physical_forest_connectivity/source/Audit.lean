import ActualBottomTopForestConnectivity
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualRetainedComponentMaps, `PhysicalForestConnectivity, `ActualBottomTopForestConnectivity]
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


#check @Poincare4D.ActualPhysicalForestConnectivity.original_retained_stage_antitone
#print axioms Poincare4D.ActualPhysicalForestConnectivity.original_retained_stage_antitone

#check @Poincare4D.ActualPhysicalForestConnectivity.retainedStarEdges_spec
#print axioms Poincare4D.ActualPhysicalForestConnectivity.retainedStarEdges_spec

#check @Poincare4D.ActualPhysicalForestConnectivity.physical_forest_connectivity
#print axioms Poincare4D.ActualPhysicalForestConnectivity.physical_forest_connectivity

#check @Poincare4D.ActualPhysicalForestConnectivity.original_bottom_forest_edges_spec
#print axioms Poincare4D.ActualPhysicalForestConnectivity.original_bottom_forest_edges_spec

#check @Poincare4D.ActualPhysicalForestConnectivity.original_top_forest_edges_spec
#print axioms Poincare4D.ActualPhysicalForestConnectivity.original_top_forest_edges_spec

#check @Poincare4D.ActualPhysicalForestConnectivity.original_bottom_forest_connectivity
#print axioms Poincare4D.ActualPhysicalForestConnectivity.original_bottom_forest_connectivity

#check @Poincare4D.ActualPhysicalForestConnectivity.original_top_forest_connectivity
#print axioms Poincare4D.ActualPhysicalForestConnectivity.original_top_forest_connectivity
