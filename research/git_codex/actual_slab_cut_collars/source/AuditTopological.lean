import ActualUpperCutCollar
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[ `ActualSlabCutRegularBands, `ActualLowerCutCollar, `ActualUpperCutCollar ]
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

set_option pp.piBinderTypes true
#check @Poincare4D.ActualSlabCutCollars.exists_actual_cut_regular_bands
#print axioms Poincare4D.ActualSlabCutCollars.exists_actual_cut_regular_bands
#check @Poincare4D.ActualSlabCutCollars.exists_actual_cut_product_data
#print axioms Poincare4D.ActualSlabCutCollars.exists_actual_cut_product_data
#check @Poincare4D.ActualSlabCutCollars.lowerNeighborhood
#print axioms Poincare4D.ActualSlabCutCollars.lowerNeighborhood
#check @Poincare4D.ActualSlabCutCollars.upperNeighborhood
#print axioms Poincare4D.ActualSlabCutCollars.upperNeighborhood
#check @Poincare4D.ActualSlabCutCollars.LowerCutCollar
#print axioms Poincare4D.ActualSlabCutCollars.LowerCutCollar
#check @Poincare4D.ActualSlabCutCollars.UpperCutCollar
#print axioms Poincare4D.ActualSlabCutCollars.UpperCutCollar
#check @Poincare4D.ActualSlabCutCollars.LowerCutCollar.zero
#print axioms Poincare4D.ActualSlabCutCollars.LowerCutCollar.zero
#check @Poincare4D.ActualSlabCutCollars.LowerCutCollar.height
#print axioms Poincare4D.ActualSlabCutCollars.LowerCutCollar.height
#check @Poincare4D.ActualSlabCutCollars.LowerCutCollar.bottom
#print axioms Poincare4D.ActualSlabCutCollars.LowerCutCollar.bottom
#check @Poincare4D.ActualSlabCutCollars.LowerCutCollar.top
#print axioms Poincare4D.ActualSlabCutCollars.LowerCutCollar.top
#check @Poincare4D.ActualSlabCutCollars.UpperCutCollar.zero
#print axioms Poincare4D.ActualSlabCutCollars.UpperCutCollar.zero
#check @Poincare4D.ActualSlabCutCollars.UpperCutCollar.height
#print axioms Poincare4D.ActualSlabCutCollars.UpperCutCollar.height
#check @Poincare4D.ActualSlabCutCollars.UpperCutCollar.bottom
#print axioms Poincare4D.ActualSlabCutCollars.UpperCutCollar.bottom
#check @Poincare4D.ActualSlabCutCollars.UpperCutCollar.top
#print axioms Poincare4D.ActualSlabCutCollars.UpperCutCollar.top
#check @Poincare4D.ActualSlabCutCollars.exists_actual_slab_cut_collars
#print axioms Poincare4D.ActualSlabCutCollars.exists_actual_slab_cut_collars
