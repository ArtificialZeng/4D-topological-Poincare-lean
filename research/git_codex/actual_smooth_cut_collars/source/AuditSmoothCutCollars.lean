import ActualSmoothCutCollarDirect
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualCutFaceSmoothStructure, `ActualSmoothCutCollarM0,
    `ActualDS177RegularFlow, `ActualSmoothCutCollars, `ActualCutFaceChartTransport,
    `ActualSmoothCutCollarDirect]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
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

set_option pp.piBinderTypes true
#check @Poincare4D.ActualSmoothCutCollars.exists_actual_smooth_cut_collars
#print axioms Poincare4D.ActualSmoothCutCollars.exists_actual_smooth_cut_collars
#check @Poincare4D.ActualSmoothCutCollars.exists_actual_ds177_regular_flow
#print axioms Poincare4D.ActualSmoothCutCollars.exists_actual_ds177_regular_flow
#check @Poincare4D.NativeRegularSlabProduct.exists_smooth_native_complete_family
#print axioms Poincare4D.NativeRegularSlabProduct.exists_smooth_native_complete_family
#check @Poincare4D.ActualSmoothCutCollars.lowerFace_isManifold
#print axioms Poincare4D.ActualSmoothCutCollars.lowerFace_isManifold
#check @Poincare4D.ActualSmoothCutCollars.upperFace_isManifold
#print axioms Poincare4D.ActualSmoothCutCollars.upperFace_isManifold
#check @Poincare4D.ActualSmoothCutCollars.lowerFace_inclusion_smooth
#print axioms Poincare4D.ActualSmoothCutCollars.lowerFace_inclusion_smooth
#check @Poincare4D.ActualSmoothCutCollars.upperFace_inclusion_smooth
#print axioms Poincare4D.ActualSmoothCutCollars.upperFace_inclusion_smooth
#check @Poincare4D.ActualSmoothCutCollars.lowerFace_boundary_iff
#print axioms Poincare4D.ActualSmoothCutCollars.lowerFace_boundary_iff
#check @Poincare4D.ActualSmoothCutCollars.upperFace_boundary_iff
#print axioms Poincare4D.ActualSmoothCutCollars.upperFace_boundary_iff
#check @Poincare4D.ActualSmoothCutCollars.SmoothLowerCutCollar.extension_smooth
#print axioms Poincare4D.ActualSmoothCutCollars.SmoothLowerCutCollar.extension_smooth
#check @Poincare4D.ActualSmoothCutCollars.SmoothUpperCutCollar.extension_smooth
#print axioms Poincare4D.ActualSmoothCutCollars.SmoothUpperCutCollar.extension_smooth
#check @Poincare4D.ActualSmoothCutCollars.SmoothLowerCutCollar.collar_smooth
#print axioms Poincare4D.ActualSmoothCutCollars.SmoothLowerCutCollar.collar_smooth
#check @Poincare4D.ActualSmoothCutCollars.SmoothUpperCutCollar.collar_smooth
#print axioms Poincare4D.ActualSmoothCutCollars.SmoothUpperCutCollar.collar_smooth
