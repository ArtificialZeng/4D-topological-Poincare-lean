import PrototypeCarrier
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualCapCarrier, `PrototypeCarrier]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency: {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Forbidden owned declaration: {n}"
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{axs}"
  for m in owned do
    let c := counts.getD m 0
    if c == 0 then throwError "Empty coverage: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{c}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

open Poincare4D.Actual4DCarrierGeometry in
section
#check @framedHandle
#check @isClosedEmbedding_carrier
#check @range_childCollar
#check @range_carrier
#check @exists_framedCap_not_mem_carrier
#check @carrier_boundary
#check @carrier_mem_boundary_iff
#check @carrier_center_not_mem_boundary
#check @carrier_range_inter_boundary
#check @disjoint_carriers
#check @carrier_ne_parentOuter
#check @childD_full_formula
#check @prototypeCarrier_level
#check @range_prototypeCarrier
#check @isClosedEmbedding_prototypeCarrier
#check @carrier_boundary_fullPrototype
#check @oldChildToActual
#check @prototypeToActual_point
end

#print axioms Poincare4D.Actual4DCarrierGeometry.isClosedEmbedding_carrier
#print axioms Poincare4D.Actual4DCarrierGeometry.range_carrier
#print axioms Poincare4D.Actual4DCarrierGeometry.exists_framedCap_not_mem_carrier
#print axioms Poincare4D.Actual4DCarrierGeometry.carrier_boundary
#print axioms Poincare4D.Actual4DCarrierGeometry.carrier_mem_boundary_iff
#print axioms Poincare4D.Actual4DCarrierGeometry.disjoint_carriers
#print axioms Poincare4D.Actual4DCarrierGeometry.carrier_ne_parentOuter
#print axioms Poincare4D.Actual4DCarrierGeometry.childD_full_formula
#print axioms Poincare4D.Actual4DCarrierGeometry.prototypeCarrier_level
#print axioms Poincare4D.Actual4DCarrierGeometry.range_prototypeCarrier
#print axioms Poincare4D.Actual4DCarrierGeometry.oldChildToActual
#print axioms Poincare4D.Actual4DCarrierGeometry.carrier_boundary_fullPrototype
