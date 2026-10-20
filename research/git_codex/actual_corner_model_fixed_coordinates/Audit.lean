import FixedCornerChartConsumers
import Lean

set_option maxHeartbeats 8000000
set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualSlotReindexing, `FreeFaceFixedCoordinates, `FixedCornerChartConsumers]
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


#print axioms Poincare4D.ActualCornerModelFixedCoordinates.slotPartition

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.slotPack

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.slotPack_active

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.slotPack_inactive

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.cornerToFixed

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.cornerToFixed_cut

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.cornerToFixed_clock

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.boundaryCornerToFixed

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.boundaryCornerToFixed_cut

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.boundaryCornerToFixed_clock

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.boundaryCornerToFixed_symm_cut

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.boundaryCornerToFixed_symm_clock

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.swapAxis

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.freeFaceToFixed

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.freeFaceToFixed_cut

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.freeFaceToFixed_clock

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.boundaryFreeFaceToFixed

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.boundaryFreeFaceToFixed_cut

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.boundaryFreeFaceToFixed_clock

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.boundaryFreeFaceToFixed_symm_cut

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.boundaryFreeFaceToFixed_symm_clock

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.changeSource

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.changeSource_target

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.fixedCornerChart_cut

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.fixedBoundaryCornerChart_laws

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.fixedFreeFaceChart_cut

#print axioms Poincare4D.ActualCornerModelFixedCoordinates.fixedBoundaryFreeFaceChart_laws
