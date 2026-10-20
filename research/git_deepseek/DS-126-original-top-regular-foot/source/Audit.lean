import ActualTopRegularFootHalfcorner
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualTopRegularFootHalfcorner]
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

#check @Poincare4D.ActualTopRegularFootHalfcorner.exists_original_top_regular_foot_halfcorner
#print axioms Poincare4D.ActualTopRegularFootHalfcorner.exists_original_top_regular_foot_halfcorner
#check @Poincare4D.ActualTopRegularFootHalfcorner.exists_original_top_regular_foot_coordinates
#check @Poincare4D.ActualTopRegularFootHalfcorner.exists_original_top_wide_foot_coordinates
#check @Poincare4D.ActualTopRegularFootHalfcorner.topCompensatedFootMap
#check @Poincare4D.ActualTopRegularFootHalfcorner.OriginalTopFootHalfcornerData
#check @Poincare4D.ActualTopRegularFootHalfcorner.UpperTopFootSource
#check @Poincare4D.ActualTopRegularFootHalfcorner.upperTopFootInclusion
#check @Poincare4D.ActualTopRegularFootHalfcorner.continuous_upperTopFootInclusion
#check @Poincare4D.ActualTopRegularFootHalfcorner.upperTopFootOrigin
#check @Poincare4D.ActualTopRegularFootHalfcorner.upperTopFootInclusion_origin
#check @Poincare4D.ActualTopRegularFootHalfcorner.upperTopFootMap
#check @Poincare4D.ActualTopRegularFootHalfcorner.continuous_upperTopFootMap
#check @Poincare4D.ActualTopRegularFootHalfcorner.upperTopFootMap_origin
#check @Poincare4D.ActualTopRegularFootHalfcorner.isPathConnected_upperTopFootSource
#check @Poincare4D.ActualTopRegularFootHalfcorner.upperTopFootMap_mem_stage
#check @Poincare4D.ActualTopRegularFootHalfcorner.upperTopFootMap_mem_retained
#check @Poincare4D.ActualTopRegularFootHalfcorner.exists_actual_retained_top_foot_preimage
#print axioms Poincare4D.ActualTopRegularFootHalfcorner.exists_actual_retained_top_foot_preimage
