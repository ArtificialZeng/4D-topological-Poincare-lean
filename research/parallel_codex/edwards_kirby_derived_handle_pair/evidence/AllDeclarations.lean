import NonemptyIndexTwoExample
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD	{m}	{← findOLean m}"
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if #[`DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodCells, `DifferentialGeometry.Topology.PiecewiseLinear.BallInterior, `DifferentialGeometry.Topology.PiecewiseLinear.BallRegularClosed, `DifferentialGeometry.Topology.PiecewiseLinear.ConePairExtension, `DifferentialGeometry.Topology.PiecewiseLinear.BallStarring, `DifferentialGeometry.Topology.PiecewiseLinear.ConeSphereBoundary, `DerivedHandlePair, `DerivedHandleLink, `BarycentricCoordinates, `DualCellCoordinates, `IndexTwoFactors, `ConeSplitGeometry, `DualCellRecombination, `DualCellProjection, `ActualDualProduct, `DualProductInverses, `ActualProductHomeomorph, `ActualProductTrace, `IndexTwoDerivedPair, `NonemptyIndexTwoExample].contains env.header.moduleNames[i.toNat]! then
        if ci.isAxiom then throwError "Own axiom {n}"
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by {n}"
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL	{env.header.moduleNames[i.toNat]!}	{n}	{n.isInternalDetail}	{isPrivateName n}	{axs.toList}"

#check EdwardsKirbyDerivedHandlePair.exists_indexTwo_derived_pair
#check EdwardsKirbyDerivedHandlePair.actualProductHomeomorph
#check EdwardsKirbyDerivedHandlePair.actual_recombine_mem_lowerTrace_iff
#check EdwardsKirbyDerivedHandlePair.exists_actual_indexTwo_example
