import UpperSurgeryTraces
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ClosedBeltBlock, `UpperSurgeryAdjunction, `UpperSurgeryTraces]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom: {n}"
        count := count+1
        counts := counts.insert moduleName (counts.getD moduleName 0+1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.ActualUpperSurgeryAdjunction.ClosedBeltBlock
#check @Poincare4D.ActualUpperSurgeryAdjunction.beltBoundaryInclusion
#check @Poincare4D.ActualUpperSurgeryAdjunction.closedBeltBlockMap
#check @Poincare4D.ActualUpperSurgeryAdjunction.closedBeltBlockMap_range
#check @Poincare4D.ActualUpperSurgeryAdjunction.wholeUpper_cover
#check @Poincare4D.ActualUpperSurgeryAdjunction.wholeUpper_intersection
#check @Poincare4D.ActualUpperSurgeryAdjunction.closedBeltBlockMap_boundary_iff
#check @Poincare4D.ActualUpperSurgeryAdjunction.attachingBoundaryMap
#check @Poincare4D.ActualUpperSurgeryAdjunction.surgeryAdjunction
#check @Poincare4D.ActualUpperSurgeryAdjunction.surgeryAdjunction_isQuotientMap
#check @Poincare4D.ActualUpperSurgeryAdjunction.upperSurgeryHomeomorph
#check @Poincare4D.ActualUpperSurgeryAdjunction.upperSurgeryHomeomorph_incoming
#check @Poincare4D.ActualUpperSurgeryAdjunction.upperSurgeryHomeomorph_block
#check @Poincare4D.ActualUpperSurgeryAdjunction.actual_wholeUpper_range_pair
#check @Poincare4D.ActualUpperSurgeryAdjunction.actual_cross_fiber_iff
#check @Poincare4D.ActualUpperSurgeryAdjunction.surgeryAdjunction_t2Space
#check @Poincare4D.ActualUpperSurgeryAdjunction.closedBeltBlockMap_nativeInterior
#check @Poincare4D.ActualUpperSurgeryAdjunction.closedBeltBlockMap_avoids_ends
#check @Poincare4D.ActualUpperSurgeryAdjunction.upperSurgeryHomeomorph_ends
#check @Poincare4D.ActualUpperSurgeryAdjunction.upperSurgeryHomeomorph_symm_ends
#print axioms Poincare4D.ActualUpperSurgeryAdjunction.upperSurgeryHomeomorph
#print axioms Poincare4D.ActualUpperSurgeryAdjunction.actual_cross_fiber_iff
#print axioms Poincare4D.ActualUpperSurgeryAdjunction.upperSurgeryHomeomorph_ends
