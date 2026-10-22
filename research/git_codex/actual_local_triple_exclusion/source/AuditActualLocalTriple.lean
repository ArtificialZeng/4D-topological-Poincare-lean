import LocalTripleConsumer
import Lean
#print axioms Poincare4D.ActualLocalTripleExclusion.exists_two_actual_triple_bumps
#print axioms Poincare4D.ActualLocalTripleExclusion.exists_actual_two_parameter_patch
#print axioms Poincare4D.ActualLocalTripleExclusion.triple_patch_relative_replacement
#print axioms Poincare4D.ActualLocalTripleExclusion.exists_small_avoiding_triple_difference
#print axioms Poincare4D.ActualLocalTripleExclusion.localTripleExclusionTarget_holds

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let owned : Array Name := #[`LocalTripleTarget,`ActualTripleBumps,`ActualTriplePatchFamily,
    `TripleDifferenceSard,`LocalTripleFinal,`LocalTripleConsumer]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let origins : Array (Name × Name) := #[
    (`DifferentialGeometry.Manifold.exists_norm_lt_regular_value_on_partialDiffeomorph,
      `DifferentialGeometry.Topology.Manifold.TransversePerturbation),
    (`PartialDiffeomorph.patchMap,`DifferentialGeometry.Topology.Manifold.MapPerturbation),
    (`Poincare4D.ManifoldRelativeCompletion.nativeInteriorChart,`NativeInteriorCharts),
    (`Poincare4D.FiniteNativePatchFamily.finiteNativePatchFamilyTarget_holds,`FinitePatchFamilyFinal),
    (`Poincare4D.ActualLocalTripleExclusion.localTripleExclusionTarget,`LocalTripleTarget)]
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
        let axs ←collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstd3 {n}: {axs}"
        counts := counts.insert mn (counts.getD mn 0+1)
        total := total+1
        liftIO <| IO.println s!"AUDIT\t{n}\t{mn}\tprivate={isPrivateName n}\tgenerated={n.isInternalDetail}\t{axs}"
  for mn in owned do
    unless counts.getD mn 0>0 do throwError "No owned declarations in {mn}"
    liftIO <| IO.println s!"MODULE\t{mn}\t{counts.getD mn 0}"
  liftIO <| IO.println s!"ALL_OWNED_STD3_SAFETY_PASS COUNT={total}"
