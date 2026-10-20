import RelativeHalfHandleHeightShear
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`RelativeHalfHandleHeightShear]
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

#check @Poincare4D.RelativeHalfHandleHeightShear.shear
#check @Poincare4D.RelativeHalfHandleHeightShear.Q
#check @Poincare4D.RelativeHalfHandleHeightShear.shear_apply
#check @Poincare4D.RelativeHalfHandleHeightShear.shear_symm_apply
#check @Poincare4D.RelativeHalfHandleHeightShear.shear_fst
#check @Poincare4D.RelativeHalfHandleHeightShear.shear_snd
#check @Poincare4D.RelativeHalfHandleHeightShear.shear_normal
#check @Poincare4D.RelativeHalfHandleHeightShear.shear_physicalBoundary_iff
#check @Poincare4D.RelativeHalfHandleHeightShear.shear_preimage_physicalBoundary
#check @Poincare4D.RelativeHalfHandleHeightShear.shear_image_physicalBoundary
#check @Poincare4D.RelativeHalfHandleHeightShear.shear_eq_self_of_normal_eq_zero
#check @Poincare4D.RelativeHalfHandleHeightShear.totalHeight
#check @Poincare4D.RelativeHalfHandleHeightShear.totalHeight_shear
#check @Poincare4D.RelativeHalfHandleHeightShear.shear_preimage_totalHeight_nonneg
#check @Poincare4D.RelativeHalfHandleHeightShear.totalHeight_shear_eq_zero_iff
#check @Poincare4D.RelativeHalfHandleHeightShear.shear_bounds
#check @Poincare4D.RelativeHalfHandleHeightShear.shear_maps_sourceBox_into_targetOpenBox
#check @Poincare4D.RelativeHalfHandleHeightShear.contDiff_ambientShear
#check @Poincare4D.RelativeHalfHandleHeightShear.contDiff_ambientShearInv
#check @Poincare4D.RelativeHalfHandleHeightShear.contDiffOn_ambientShear_corner
#check @Poincare4D.RelativeHalfHandleHeightShear.contDiffOn_ambientShearInv_corner
#check @Poincare4D.RelativeHalfHandleHeightShear.toAmbient_shear
#check @Poincare4D.RelativeHalfHandleHeightShear.toAmbient_shear_symm
#print axioms Poincare4D.RelativeHalfHandleHeightShear.shear
#print axioms Poincare4D.RelativeHalfHandleHeightShear.totalHeight_shear
#print axioms Poincare4D.RelativeHalfHandleHeightShear.shear_preimage_totalHeight_nonneg
#print axioms Poincare4D.RelativeHalfHandleHeightShear.shear_bounds
#print axioms Poincare4D.RelativeHalfHandleHeightShear.shear_maps_sourceBox_into_targetOpenBox
#print axioms Poincare4D.RelativeHalfHandleHeightShear.contDiff_ambientShear
#print axioms Poincare4D.RelativeHalfHandleHeightShear.contDiff_ambientShearInv
