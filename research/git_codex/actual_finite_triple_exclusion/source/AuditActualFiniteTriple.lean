import ContinuousTripleExclusion
import Lean

#print axioms Poincare4D.ActualFiniteTripleExclusion.exists_indexed_original_triple_data
#print axioms Poincare4D.ActualFiniteTripleExclusion.master_after_two_updates
#print axioms Poincare4D.ActualFiniteTripleExclusion.exists_finite_triple_free_master_parameter
#print axioms Poincare4D.ActualFiniteTripleExclusion.finiteTripleExclusionTarget_holds
#print axioms Poincare4D.ActualFiniteTripleExclusion.original_continuous_map_finite_general_position

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`FiniteTripleExclusionTarget,`OriginalTripleGeometry,
    `OriginalTriplePacket,`TripleMasterAlgebra,`TripleResidualStability,`FiniteTripleChoice,
    `FiniteTripleNoCoincidences,`TripleMasterRelative,`FiniteTripleExclusionFinal,
    `FiniteTripleConsumer,`ContinuousTripleExclusion]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let origins : Array (Name × Name) := #[
    (`Poincare4D.ActualFiniteTripleExclusion.finiteTripleExclusionTarget,`FiniteTripleExclusionTarget),
    (`Poincare4D.ActualTripleMasterBall.tripleMasterBallTarget_holds,`TripleMasterBall),
    (`Poincare4D.ActualTriplePatchStep.fixedTriplePatchStepTarget_holds,`FixedTriplePatchStep),
    (`Poincare4D.ActualLocalTripleExclusion.exists_small_avoiding_triple_difference,`TripleDifferenceSard),
    (`Poincare4D.FiniteNativePatchFamily.finiteNativePatchFamilyTarget_holds,`FinitePatchFamilyFinal),
    (`Poincare4D.ActualFiniteSelfTransversality.continuousSelfTransversalityTarget_holds,`ContinuousSelfTransversality),
    (`DifferentialGeometry.Manifold.exists_norm_lt_regular_value_on_partialDiffeomorph,
      `DifferentialGeometry.Topology.Manifold.TransversePerturbation),
    (`PartialDiffeomorph.patchMap,`DifferentialGeometry.Topology.Manifold.MapPerturbation),
    (`Poincare4D.ManifoldRelativeCompletion.nativeInteriorChart,`NativeInteriorCharts)]
  for (n,expected) in origins do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original {n}"
    unless env.header.moduleNames[idx.toNat]! == expected do throwError "Changed origin {n}"
    liftIO <| IO.println s!"ORIGIN\t{n}\t{expected}"
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let mn := env.header.moduleNames[idx.toNat]!
      if owned.contains mn then
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned axiom/unsafe/partial/implementedBy {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstd3 {n}: {axs}"
        counts := counts.insert mn (counts.getD mn 0 + 1)
        total := total + 1
        liftIO <| IO.println s!"AUDIT\t{n}\t{mn}\tprivate={isPrivateName n}\tgenerated={n.isInternalDetail}\t{axs}"
  for mn in owned do
    unless counts.getD mn 0 > 0 do throwError "No owned declarations in {mn}"
    liftIO <| IO.println s!"MODULE\t{mn}\t{counts.getD mn 0}"
  liftIO <| IO.println s!"ALL_OWNED_STD3_SAFETY_PASS COUNT={total}"
