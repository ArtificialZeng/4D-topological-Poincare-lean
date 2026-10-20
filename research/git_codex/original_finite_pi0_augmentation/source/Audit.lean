import OriginalFinitePi0Augmentation
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalForestEndpoints, `OriginalFiniteStageGeometry, `OriginalFinitePi0Augmentation]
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


#check @Poincare4D.OriginalFinitePi0Augmentation.exists_bottom_forest_endpoints
#print axioms Poincare4D.OriginalFinitePi0Augmentation.exists_bottom_forest_endpoints

#check @Poincare4D.OriginalFinitePi0Augmentation.exists_top_forest_endpoints
#print axioms Poincare4D.OriginalFinitePi0Augmentation.exists_top_forest_endpoints

#check @Poincare4D.OriginalFinitePi0Augmentation.bottom_endpoint_prerequisites
#print axioms Poincare4D.OriginalFinitePi0Augmentation.bottom_endpoint_prerequisites

#check @Poincare4D.OriginalFinitePi0Augmentation.top_endpoint_prerequisites
#print axioms Poincare4D.OriginalFinitePi0Augmentation.top_endpoint_prerequisites

#check @Poincare4D.OriginalFinitePi0Augmentation.exists_finite_stage_geometry
#print axioms Poincare4D.OriginalFinitePi0Augmentation.exists_finite_stage_geometry

#check @Poincare4D.OriginalFinitePi0Augmentation.FiniteStageGeometry.Aplus_closed
#print axioms Poincare4D.OriginalFinitePi0Augmentation.FiniteStageGeometry.Aplus_closed

#check @Poincare4D.OriginalFinitePi0Augmentation.FiniteStageGeometry.Aplus_bottom_trace
#print axioms Poincare4D.OriginalFinitePi0Augmentation.FiniteStageGeometry.Aplus_bottom_trace

#check @Poincare4D.OriginalFinitePi0Augmentation.FiniteStageGeometry.Aplus_top_trace
#print axioms Poincare4D.OriginalFinitePi0Augmentation.FiniteStageGeometry.Aplus_top_trace

#check @Poincare4D.OriginalFinitePi0Augmentation.FiniteStageGeometry.bottom_uniform_connectivity
#print axioms Poincare4D.OriginalFinitePi0Augmentation.FiniteStageGeometry.bottom_uniform_connectivity

#check @Poincare4D.OriginalFinitePi0Augmentation.FiniteStageGeometry.top_uniform_connectivity
#print axioms Poincare4D.OriginalFinitePi0Augmentation.FiniteStageGeometry.top_uniform_connectivity

#check @Poincare4D.OriginalFinitePi0Augmentation.exists_original_finite_pi0_augmentation
#print axioms Poincare4D.OriginalFinitePi0Augmentation.exists_original_finite_pi0_augmentation
