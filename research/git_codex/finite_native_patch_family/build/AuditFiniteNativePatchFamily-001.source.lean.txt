import FiniteMasterNearDiagonal
import Lean
#print axioms Poincare4D.FiniteNativePatchFamily.exists_ordered_joint_smooth
#print axioms Poincare4D.FiniteNativePatchFamily.finiteNativePatchFamilyTarget_holds
#print axioms Poincare4D.FiniteNativePatchFamily.master_after_coordinate_update
#print axioms Poincare4D.FiniteNativePatchFamily.exists_master_uniform_near_diagonal

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`FinitePatchFamilyTarget,`CompactParameterTube,`FinitePatchAlgebra,
    `ParametricPatchStep,`FiniteMasterJointSmooth,`FinitePatchFamilyFinal,`FinitePatchPrefixEquations,
    `FinitePatchFamilyConsumer,`FiniteMasterNearDiagonal,
    `DifferentialGeometry.Topology.Manifold.MapPerturbation]
  let origins : Array (Name × Name) := #[
    (`PartialDiffeomorph.patchMap,`DifferentialGeometry.Topology.Manifold.MapPerturbation),
    (`PartialDiffeomorph.contMDiffOn_patchMap,`DifferentialGeometry.Topology.Manifold.MapPerturbation),
    (`Poincare4D.ParametricImmersionSeparation.parametric_uniform_separation,`ParametricUniformSeparation),
    (`Poincare4D.FiniteNativePatchFamily.masterFamily,`FinitePatchFamilyTarget)]
  for (n,expected) in origins do
    let some idx := env.getModuleIdxFor? n | throwError "Missing origin {n}"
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
