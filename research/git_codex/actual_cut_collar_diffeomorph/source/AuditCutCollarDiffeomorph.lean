import ActualCutCollarDiffeomorph
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualHalfspaceCollarMaps, `ActualFiniteSlabSmoothFactor,
    `ActualCutCollarDiffeomorph]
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
#check @Poincare4D.ActualCutCollarDiffeomorph.exists_actual_cut_collar_diffeomorphisms
#print axioms Poincare4D.ActualCutCollarDiffeomorph.exists_actual_cut_collar_diffeomorphisms
#check @Poincare4D.ActualCutCollarDiffeomorph.finiteSlab_contMDiffWithinAt_iff
#print axioms Poincare4D.ActualCutCollarDiffeomorph.finiteSlab_contMDiffWithinAt_iff
#check @Poincare4D.ActualCutCollarDiffeomorph.finiteSlab_contMDiff_iff
#print axioms Poincare4D.ActualCutCollarDiffeomorph.finiteSlab_contMDiff_iff
#check @Poincare4D.ActualCutCollarDiffeomorph.collarTimeHomeomorph
#check @Poincare4D.ActualCutCollarDiffeomorph.collarTime_nonempty
#check @Poincare4D.ActualCutCollarDiffeomorph.collarTime_contMDiff_iff
#print axioms Poincare4D.ActualCutCollarDiffeomorph.collarTime_contMDiff_iff
#check @Poincare4D.ActualCutCollarDiffeomorph.lowerHalfspaceHomeomorph_smooth
#check @Poincare4D.ActualCutCollarDiffeomorph.lowerHalfspaceHomeomorph_symm_smooth
#check @Poincare4D.ActualCutCollarDiffeomorph.upperHalfspaceHomeomorph_smooth
#check @Poincare4D.ActualCutCollarDiffeomorph.upperHalfspaceHomeomorph_symm_smooth
#check @Poincare4D.ActualCutCollarDiffeomorph.lowerHalfspaceHomeomorph_laws
#print axioms Poincare4D.ActualCutCollarDiffeomorph.lowerHalfspaceHomeomorph_laws
#check @Poincare4D.ActualCutCollarDiffeomorph.upperHalfspaceHomeomorph_laws
#print axioms Poincare4D.ActualCutCollarDiffeomorph.upperHalfspaceHomeomorph_laws
