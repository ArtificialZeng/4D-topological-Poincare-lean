import ActualChangedCutFrontier
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[ `ActualChangedCutPieces, `ActualChangedCutFrontier ]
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


#print axioms Poincare4D.ActualChangedCutAttachment.oldTail
#print axioms Poincare4D.ActualChangedCutAttachment.wholeObstacle
#print axioms Poincare4D.ActualChangedCutAttachment.bottomFootInterior
#print axioms Poincare4D.ActualChangedCutAttachment.topFootInterior
#print axioms Poincare4D.ActualChangedCutAttachment.removedFootInteriors
#print axioms Poincare4D.ActualChangedCutAttachment.retainedOldCut
#print axioms Poincare4D.ActualChangedCutAttachment.bottomFreeFace
#print axioms Poincare4D.ActualChangedCutAttachment.topFreeFace
#print axioms Poincare4D.ActualChangedCutAttachment.remainingFreeFaces
#print axioms Poincare4D.ActualChangedCutAttachment.removedFootInteriors_subset_whole
#print axioms Poincare4D.ActualChangedCutAttachment.removedFootInteriors_subset_new_interior
#print axioms Poincare4D.ActualChangedCutAttachment.remainingFreeFaces_subset_frontier
#print axioms Poincare4D.ActualChangedCutAttachment.frontier_iff_off_whole
#print axioms Poincare4D.ActualChangedCutAttachment.bottom_old_not_removed_is_free
#print axioms Poincare4D.ActualChangedCutAttachment.top_old_not_removed_is_free
#print axioms Poincare4D.ActualChangedCutAttachment.retainedOldCut_subset_frontier
#print axioms Poincare4D.ActualChangedCutAttachment.frontier_eq_retained_union_free
#print axioms Poincare4D.ActualChangedCutAttachment.retainedOldCut_eq_frontier_inter
#print axioms Poincare4D.ActualChangedCutAttachment.retainedOldCut_isClosed
#print axioms Poincare4D.ActualChangedCutAttachment.retainedOldCut_isCompact
