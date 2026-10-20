import ActualRadialExteriorFlow
import Lean
set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`PrescribedLocalFieldGluing, `NativeOriginalLocalFields, `ActualRadialExteriorPatch, `ActualRadialExteriorFlow]
  -- Memoize the header projection: its getter maps over ALL module data.
  -- Recomputing it for every declaration made the first gate CPU-bound.
  let moduleNames := env.header.moduleNames
  let constants := env.constants.toList
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in constants do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom: {n}"
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0+1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"



#check @Poincare4D.ActualRadialExteriorPatch.glue_compact_fields_with_prescribed_local_field
#print axioms Poincare4D.ActualRadialExteriorPatch.glue_compact_fields_with_prescribed_local_field
#check @Poincare4D.ActualRadialExteriorPatch.exists_original_radial_exterior_field
#print axioms Poincare4D.ActualRadialExteriorPatch.exists_original_radial_exterior_field
#check @Poincare4D.ActualRadialExteriorPatch.exists_joint_radial_exterior_field
#print axioms Poincare4D.ActualRadialExteriorPatch.exists_joint_radial_exterior_field

#check @Poincare4D.ActualRadialExteriorPatch.exists_joint_radial_exterior_field_and_flow
#print axioms Poincare4D.ActualRadialExteriorPatch.exists_joint_radial_exterior_field_and_flow
#check @Poincare4D.ActualRadialExteriorPatch.ActualRadialExteriorFlow.height_mem_crossing_slab
#print axioms Poincare4D.ActualRadialExteriorPatch.ActualRadialExteriorFlow.height_mem_crossing_slab
