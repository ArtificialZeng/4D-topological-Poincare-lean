import ActualTargetWindowEndpoints
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualTargetWindowRealization, `ActualTargetWindowBandBounds, `ActualTargetWindowMarkings, `ActualTargetWindowEndpoints]
  let moduleNames := env.header.moduleNames
  let mut count : Nat := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy {n}"
        if ci.isAxiom then throwError "Owned axiom {n}"
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  if count == 0 then throwError "No owned declarations audited"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowProduct.actualWindowHomeo
#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowProduct.targetInterior_gauge
#check @Poincare4D.ActualBoundaryPsi.TargetWindowProduct.actualWindowHomeo

#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowProduct.floorSurf_subset_targetWindowCoord
#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowProduct.ceilingSurf_subset_targetWindowCoord
#print axioms Poincare4D.ActualBoundaryPsi.TargetWindowProduct.floorSurf_outer_compatibility
