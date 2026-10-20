import ConnellyAdjoinedRegions
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ConnellyExpandedRegions, `ConnellyAdjoinedRegions]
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

#print axioms Poincare4D.ConnellyExpandedRegions.expandedRegion_isClosed

#print axioms Poincare4D.ConnellyExpandedRegions.expandedRegion_antitone

#print axioms Poincare4D.ConnellyExpandedRegions.expandedRegion_zero

#print axioms Poincare4D.ConnellyExpandedRegions.expandedRegion_neg_one

#print axioms Poincare4D.ConnellyExpandedRegions.product_mem_markedRegion_iff

#print axioms Poincare4D.ConnellyExpandedRegions.compact_closure_difference

#print axioms Poincare4D.ConnellyExpandedRegions.graphPoint

#print axioms Poincare4D.ConnellyExpandedRegions.graphPoint_zero

#print axioms Poincare4D.ConnellyExpandedRegions.graphPoint_neg_one

#print axioms Poincare4D.ConnellyExpandedRegions.adjoined_mem_expandedRegion_iff

#print axioms Poincare4D.ConnellyExpandedRegions.adjoined_at_graphPoint

#print axioms Poincare4D.ConnellyExpandedRegions.graphPoint_mem_range_adjoined_iff
