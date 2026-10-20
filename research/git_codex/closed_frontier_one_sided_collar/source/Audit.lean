import ClosedFrontierOneSidedCollar
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[ `ClosedFrontierPatch, `ClosedOneSidedCollar, `OneSidedCollarOpenImage, `ClosedFrontierOneSidedCollar ]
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

#print axioms Poincare4D.ClosedFrontierOneSidedCollar.zeroClosed_isClosedEmbedding
#print axioms Poincare4D.ClosedFrontierOneSidedCollar.compactPatch_isCompact
#print axioms Poincare4D.ClosedFrontierOneSidedCollar.openPatch_isOpen
#print axioms Poincare4D.ClosedFrontierOneSidedCollar.openPatch_subset_compactPatch
#print axioms Poincare4D.ClosedFrontierOneSidedCollar.patchHomeomorph
#print axioms Poincare4D.ClosedFrontierOneSidedCollar.oneSidedCollar_isClosedEmbedding
#print axioms Poincare4D.ClosedFrontierOneSidedCollar.oneSidedCollar_zero
#print axioms Poincare4D.ClosedFrontierOneSidedCollar.oneSidedCollar_frontier_iff
#print axioms Poincare4D.ClosedFrontierOneSidedCollar.oneSidedCollar_physical_iff
#print axioms Poincare4D.ClosedFrontierOneSidedCollar.openCollarPart_image
#print axioms Poincare4D.ClosedFrontierOneSidedCollar.oneSidedCollar_openPart_isOpen
#print axioms Poincare4D.ClosedFrontierOneSidedCollar.center_mem_openCollarImage
#print axioms Poincare4D.ClosedFrontierOneSidedCollar.exists_closed_frontier_one_sided_collar
#print axioms Poincare4D.ClosedFrontierOneSidedCollar.exists_closed_frontier_one_sided_collar_preserving
