import RawSmoothComponentConsumer
import Lean

#check Poincare4D.SmoothComponentLift.smoothComponentLiftTarget_holds
#check Poincare4D.SmoothComponentLift.actualSmoothComponentFactorTarget_holds
#check @Poincare4D.SmoothComponentLift.actualAmbientComponentLift_smooth
#check @Poincare4D.SmoothComponentLift.actualComponent_mfderiv_eq
#check @Poincare4D.SmoothComponentLift.actualComponent_ambient_mfderiv
#check @Poincare4D.SmoothComponentLift.actualAmbientComponentLift_injective_mfderiv
#print axioms Poincare4D.SmoothComponentLift.smoothComponentLiftTarget_holds
#print axioms Poincare4D.SmoothComponentLift.actualSmoothComponentFactorTarget_holds
#print axioms Poincare4D.SmoothComponentLift.mfderiv_component_eq
#print axioms Poincare4D.SmoothComponentLift.actualComponent_isManifold
#print axioms Poincare4D.SmoothComponentLift.actualComponent_ambient_mfderiv
#print axioms Poincare4D.SmoothComponentLift.original_whole_map_smooth_component_consumer

example : Poincare4D.SmoothComponentLift.smoothComponentLiftTarget :=
  Poincare4D.SmoothComponentLift.smoothComponentLiftTarget_holds
example : Poincare4D.SmoothComponentLift.actualSmoothComponentFactorTarget :=
  Poincare4D.SmoothComponentLift.actualSmoothComponentFactorTarget_holds

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SmoothComponentLiftTarget, `SmoothComponentLift,
    `ActualSmoothComponentFactor, `RawSmoothComponentConsumer]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => env.mainModule
    if owned.contains moduleName || moduleName == env.mainModule then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do
        throwError "Nonstandard transitive dependencies for {n}: {axs}"
      if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unsafe/partial/implementedBy: {n}"
      if ci.isAxiom then throwError "Owned axiom declaration: {n}"
      count := count + 1
      counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
      liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  for (decl, expected) in #[
    (`Poincare4D.ActualDETLevelComponent.componentLift, `ActualDETLevelComponent),
    (`Poincare4D.ActualDETLevelComponent.actual_level_component_isOpen, `ActualDETLevelComponent),
    (`Poincare4D.ActualRegularMiddleLevelSmooth.actualFullLevelSmoothChartedSpace, `ActualFullLevelSmoothStructure),
    (`Poincare4D.ActualRegularMiddleLevelSmooth.actualFullLevel_contMDiff_iff, `ActualFullLevelSmoothFactor),
    (`DifferentialGeometry.mfderiv_subtype_val, `DifferentialGeometry.Topology.Manifold.OpenSubtype),
    (`ContMDiff.subtypeVal_comp_iff, `Mathlib.Geometry.Manifold.ContMDiff.Basic)] do
    let some idx := env.getModuleIdxFor? decl | throwError "Missing supplier {decl}"
    let actual := moduleNames[idx.toNat]!
    unless actual == expected do throwError "Supplier shadowing: {decl} from {actual} expected {expected}"
    liftIO <| IO.println s!"ORIGIN\t{decl}\t{actual}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "SMOOTH_COMPONENT_LIFT_ALL_OWNED_STD3_SAFETY_PASS"

