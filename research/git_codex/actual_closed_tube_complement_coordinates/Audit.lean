import ClosedTubeComplementCoordinates
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ClosedTubeComplementCoordinates]
  let moduleNames := env.header.moduleNames
  let constants := env.constants.toList
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in constants do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom: {n}"
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0+1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.ClosedTubeComplementCoordinates.closedNormalInclusion
#check @Poincare4D.ClosedTubeComplementCoordinates.closedTubeMap
#check @Poincare4D.ClosedTubeComplementCoordinates.closedTubeSet_compact
#check @Poincare4D.ClosedTubeComplementCoordinates.closedTubeSet_closed
#check @Poincare4D.ClosedTubeComplementCoordinates.closedTubeSet_subset_tube
#check @Poincare4D.ClosedTubeComplementCoordinates.tube_mem_closedTube_iff
#check @Poincare4D.ClosedTubeComplementCoordinates.closedTubeExterior_union_tube
#check @Poincare4D.ClosedTubeComplementCoordinates.closedTubeOverlap_eq
#check @Poincare4D.ClosedTubeComplementCoordinates.annulusTubeHomeomorph
#check @Poincare4D.ClosedTubeComplementCoordinates.annulusTube_inclusion
#check @Poincare4D.ClosedTubeComplementCoordinates.annulusTube_inclusion_ambient
#check @Poincare4D.ClosedTubeComplementCoordinates.closedTube_exterior_geometry
#print axioms Poincare4D.ClosedTubeComplementCoordinates.annulusTubeHomeomorph
#print axioms Poincare4D.ClosedTubeComplementCoordinates.closedTube_exterior_geometry
