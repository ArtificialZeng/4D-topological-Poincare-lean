import ThreeFourCellResident
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`HighCellOverlap, `HighCellFundamentalGroup,
    `HighCellConnectedness, `FiniteHighCellSequence, `ThreeFourCellResident]
  let references : Array Name := #[
    `DifferentialGeometry.Topology.VanKampen.CellAttachment,
    `DifferentialGeometry.Topology.VanKampen.SimplyConnectedCover,
    `DifferentialGeometry.Topology.VanKampen.CellAttachmentFundamentalGroup]
  let moduleNames := env.header.moduleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut ownCount : Nat := 0
  let mut referenceCount : Nat := 0
  let mut seen : Array Name := #[]
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := moduleNames[idx.toNat]!
      if targets.contains m || references.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do
          throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy declaration: {n}"
        if ci.isAxiom then throwError "Unexpected owned mathematical axiom: {n}"
        if targets.contains m then ownCount := ownCount + 1
        else referenceCount := referenceCount + 1
        unless seen.contains m do seen := seen.push m
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless (targets ++ references).all seen.contains do throwError "Missing expected audited module"
  if ownCount == 0 then throwError "No owned mathematical declarations"
  liftIO <| IO.println s!"COUNT_OWN\t{ownCount}"
  liftIO <| IO.println s!"COUNT_REUSED_REFERENCE\t{referenceCount}"

#check @Poincare4D.HighIndexCellPi1.simplyConnected_overlap
#check @Poincare4D.HighIndexCellPi1.highCellAdjunctionLower_bijective
#check @Poincare4D.HighIndexCellPi1.highCellAdjunctionLowerEquiv_toMonoidHom
#check @Poincare4D.HighIndexCellPi1.fourCellAdjunctionLower_bijective
#check @Poincare4D.HighIndexCellPi1.HighCellSequence.map_bijective
#check @Poincare4D.HighIndexCellPi1.HighCellSequence.pi1Equiv_toMonoidHom
#check @Poincare4D.HighIndexCellPi1.HighCellSequence.simplyConnected_iff
#check @Poincare4D.HighIndexCellPi1.pointThreeFourSequence
#check @Poincare4D.HighIndexCellPi1.threeCell_center_not_in_lower
#print axioms Poincare4D.HighIndexCellPi1.highCellAdjunctionLower_bijective
#print axioms Poincare4D.HighIndexCellPi1.HighCellSequence.map_bijective
#print axioms Poincare4D.HighIndexCellPi1.HighCellSequence.simplyConnected_iff
#print axioms DifferentialGeometry.Topology.CellAttachment.fundamentalGroup_cellAdjunctionLower_bijective

#check @Poincare4D.HighIndexCellPi1.simplyConnected_iff_based_pi1_trivial
#check @Poincare4D.HighIndexCellPi1.HighCellSequence.targetPathConnected
#check @Poincare4D.HighIndexCellPi1.pointThreeFour_pi1_bijective
#check @Poincare4D.HighIndexCellPi1.pointThreeFour_simplyConnected
#print axioms Poincare4D.HighIndexCellPi1.simplyConnected_overlap
#print axioms Poincare4D.HighIndexCellPi1.highCellAdjunctionLowerEquiv_toMonoidHom
#print axioms Poincare4D.HighIndexCellPi1.HighCellSequence.pi1Equiv_toMonoidHom
#print axioms Poincare4D.HighIndexCellPi1.pointThreeFour_simplyConnected
#print axioms Poincare4D.HighIndexCellPi1.threeCell_center_not_in_lower
