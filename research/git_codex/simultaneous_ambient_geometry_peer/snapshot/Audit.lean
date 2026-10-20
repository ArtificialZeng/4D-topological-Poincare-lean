import SimultaneousProductDiffeomorphism
import Lean
set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualBandAmbientBelt,`ActualBandAmbientEnds,`ActualTubeAmbientDynamics,`AmbientTransverseParallelSlices,`CompactIdentityExtension,`CompactNormalPlaneFlow,`NormalPlaneCutoff,`NormalPlaneDynamics,`NormalProductDynamics,`SameTubeCompactDynamics,`FiniteNormalReadingRegularValues,`FiniteTransverseParallelSlices,`ActualLevelSimultaneousEnds,`ControlledNormalProducts,`ControlledTubeAmbient,`FiniteAmbientComposition,`FiniteParallelChoices,`SeparatedTubeSupports,`SimultaneousAmbientFamily,`SimultaneousFiniteTransversality,`SimultaneousProductDiffeomorphism]
  -- Memoize the header projection: its getter maps over ALL module data.
  -- Recomputing it for every declaration made the first gate CPU-bound.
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
        liftIO <| IO.println s!"AUDIT\t{n}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"

set_option pp.universes true in
#check @Poincare4D.ActualTubeParallelAmbientIsotopy.compactPlaneFlow_domain_univ
#print axioms Poincare4D.ActualTubeParallelAmbientIsotopy.compactPlaneFlow_domain_univ


set_option pp.universes true in
#check @Poincare4D.ActualTubeParallelAmbientIsotopy.actualTubeAmbientDiffeomorph_zero_section
#print axioms Poincare4D.ActualTubeParallelAmbientIsotopy.actualTubeAmbientDiffeomorph_zero_section


set_option pp.universes true in
#check @Poincare4D.ActualTubeParallelAmbientIsotopy.actualTubeAmbientDiffeomorph_protected
#print axioms Poincare4D.ActualTubeParallelAmbientIsotopy.actualTubeAmbientDiffeomorph_protected


set_option pp.universes true in
#check @Poincare4D.ActualTubeParallelAmbientIsotopy.actualTubeAmbientDiffeomorph_joint_smooth
#print axioms Poincare4D.ActualTubeParallelAmbientIsotopy.actualTubeAmbientDiffeomorph_joint_smooth


set_option pp.universes true in
#check @Poincare4D.NormalTubeParallelTransversality.exists_small_common_regular_normal_value
#print axioms Poincare4D.NormalTubeParallelTransversality.exists_small_common_regular_normal_value


set_option pp.universes true in
#check @Poincare4D.NormalTubeParallelTransversality.exists_small_common_finite_transverse_parallel_slice
#print axioms Poincare4D.NormalTubeParallelTransversality.exists_small_common_finite_transverse_parallel_slice


set_option pp.universes true in
#check @Poincare4D.SimultaneousFiniteAmbientTransversality.finiteAmbientCompose_on_core
#print axioms Poincare4D.SimultaneousFiniteAmbientTransversality.finiteAmbientCompose_on_core


set_option pp.universes true in
#check @Poincare4D.SimultaneousFiniteAmbientTransversality.exists_simultaneous_finite_ambient_transversality
#print axioms Poincare4D.SimultaneousFiniteAmbientTransversality.exists_simultaneous_finite_ambient_transversality


set_option pp.universes true in
#check @Poincare4D.SimultaneousFiniteAmbientTransversality.simultaneousAmbient_endpoint
#print axioms Poincare4D.SimultaneousFiniteAmbientTransversality.simultaneousAmbient_endpoint


set_option pp.universes true in
#check @Poincare4D.SimultaneousFiniteAmbientTransversality.simultaneousAmbient_joint_inverse_smooth
#print axioms Poincare4D.SimultaneousFiniteAmbientTransversality.simultaneousAmbient_joint_inverse_smooth


set_option pp.universes true in
#check @Poincare4D.SimultaneousFiniteAmbientTransversality.simultaneousProductDiffeomorph
#print axioms Poincare4D.SimultaneousFiniteAmbientTransversality.simultaneousProductDiffeomorph


set_option pp.universes true in
#check @Poincare4D.SimultaneousFiniteAmbientTransversality.exists_actual_level_simultaneous_ambient_protecting_ends
#print axioms Poincare4D.SimultaneousFiniteAmbientTransversality.exists_actual_level_simultaneous_ambient_protecting_ends
