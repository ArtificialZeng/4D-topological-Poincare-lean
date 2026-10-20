import ConnellyFiniteLowering
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[ `ConnellyPeakedCutoffs, `ConnellyFiniteLowering ]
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


#print axioms Poincare4D.ConnellyFiniteCoverLowering.exists_peaked_cutoffs_of_finite_cover
#print axioms Poincare4D.ConnellyFiniteCoverLowering.exists_peaked_cutoffs_of_compact_finite_cover
#print axioms Poincare4D.ConnellyFiniteCoverLowering.exists_finite_peaked_cutoffs
#print axioms Poincare4D.ConnellyFiniteCoverLowering.cutoff_zero_of_not_mem
#print axioms Poincare4D.ConnellyFiniteCoverLowering.depth_succ
#print axioms Poincare4D.ConnellyFiniteCoverLowering.depth_mem
#print axioms Poincare4D.ConnellyFiniteCoverLowering.depth_antitone
#print axioms Poincare4D.ConnellyFiniteCoverLowering.depth_bottom_persists
#print axioms Poincare4D.ConnellyFiniteCoverLowering.depth_bottom_of_hit
#print axioms Poincare4D.ConnellyFiniteCoverLowering.depth_add_one_eq_prod
#print axioms Poincare4D.ConnellyFiniteCoverLowering.boundedDepth
#print axioms Poincare4D.ConnellyFiniteCoverLowering.finiteDepth_terminal
#print axioms Poincare4D.ConnellyFiniteCoverLowering.finiteDepth_after_terminal
#print axioms Poincare4D.ConnellyFiniteCoverLowering.finiteBoundedDepth_terminal
#print axioms Poincare4D.ConnellyFiniteCoverLowering.exists_compact_cover_lowering
