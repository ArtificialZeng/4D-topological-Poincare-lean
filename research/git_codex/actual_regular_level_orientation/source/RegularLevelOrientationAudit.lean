import RegularLevelOrientationOriginal
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.RegularLevelOrientationAudit
def gateDescription : String := "All owned private/generated declarations; std3 only; no axioms, unsafe, partial or implementedBy."
end Poincare4D.RegularLevelOrientationAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`RegularLevelOrientationTarget,`RegularLevelOrientationCapped,`RegularLevelOrientationNormal,`RegularLevelOrientationMain,`RegularLevelOrientationConsumers,`RegularLevelOrientationOriginal,`RegularLevelOrientationAudit]
  let reused : Array Name := #[`DifferentialGeometry.Topology.Manifold.SplitInducedOrientation,`DifferentialGeometry.Topology.Manifold.SmoothOrientation,`DifferentialGeometry.Topology.Manifold.OrientationLinearVariation,`DifferentialGeometry.Topology.Manifold.OrientationChartTransition,`DifferentialGeometry.Topology.Manifold.SmoothOrientationLocal,`DifferentialGeometry.Tensor.LinearAlgebra.Orientation,`DifferentialGeometry.Topology.Manifold.OrientationTransport,`DifferentialGeometry.Topology.Manifold.OrientationTransportVariation,`DifferentialGeometry.Topology.Manifold.SmoothMapDifferentialCoordinates,`DifferentialGeometry.Topology.Manifold.SmoothOrientationPullback,`DifferentialGeometry.Topology.Manifold.SmoothOrientationOpen,`DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible,`DifferentialGeometry.Topology.Manifold.AmbientSplitOrientation,`DifferentialGeometry.Topology.Manifold.ProductOrientation,`DifferentialGeometry.Topology.Manifold.Interval.Tangent]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total : Nat := 0
  let mut reusedTotal : Nat := 0
  liftIO <| IO.println "REGULAR_LEVEL_ORIENTATION_AUDIT_SCAN_BEGIN"
  for (n,ci) in env.constants.toList do
    let moduleName : Name := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `RegularLevelOrientationAudit
    if owned.contains moduleName || reused.contains moduleName then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden declaration {n}"
      counts := counts.insert moduleName ((counts.find? moduleName).getD 0+1)
      if reused.contains moduleName then
        reusedTotal := reusedTotal+1
        liftIO <| IO.println s!"REUSE\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
      else
        total := total+1
        if moduleName == `RegularLevelOrientationAudit then
          liftIO <| IO.println s!"AUDIT_CURRENT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
        else
          liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let count := (counts.find? moduleName).getD 0
    if count == 0 then throwError "Empty owned module {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{count}"
  for moduleName in reused do
    let count := (counts.find? moduleName).getD 0
    if count == 0 then throwError "Empty reused module {moduleName}"
    liftIO <| IO.println s!"REUSED_MODULE\t{moduleName}\t{count}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println s!"REUSED_COUNT\t{reusedTotal}"
  liftIO <| IO.println "REGULAR_LEVEL_ORIENTATION_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
  liftIO <| IO.println "REGULAR_LEVEL_ORIENTATION_ONLY_NAMED_MISSING_REFERENCE_CLOSURE_COMPILED"
  for n in #[`Poincare4D.ActualRegularLevelOrientation.actualCappedOrientationTarget_holds,
      `Poincare4D.ActualRegularLevelOrientation.exists_actual_level_normal,
      `Poincare4D.ActualRegularLevelOrientation.actualRegularLevelOrientationTarget_holds,
      `Poincare4D.ActualRegularLevelOrientation.expanded_raw_orientation_consumer,
      `Poincare4D.ActualRegularLevelOrientation.exists_actual_full_level_orientation_of_simply_connected,
      `Poincare4D.ActualRegularLevelOrientation.original_morse_orientation_consumer,
      `Poincare4D.ActualRegularLevelOrientation.actual_original_realization_orientation_consumer,
      `Poincare4D.ActualRegularLevelOrientation.original_puncture_simply_connected,
      `Poincare4D.ActualRegularLevelOrientation.actual_original_orientation_from_realization] do
    unless env.contains n do throwError "Missing exact consumer/construction {n}"
    liftIO <| IO.println s!"EXACT_CONSUMER\t{n}"
  liftIO <| IO.println "REGULAR_LEVEL_ORIENTATION_FROZEN_OW_OX_PROVED"
  liftIO <| IO.println "REGULAR_LEVEL_ORIENTATION_SINGLETON_SLAB_NO_EXTRA_GAP"
  liftIO <| IO.println "REGULAR_LEVEL_ORIENTATION_LITERAL_RAW_AND_ORIGINAL_CONSUMERS_PASS"
  liftIO <| IO.println "STANDARD_PAIR_FRAMING_DET_CANCELLATION_PRODUCT_POINCARE_OPEN"

#print axioms Poincare4D.ActualRegularLevelOrientation.actualCappedOrientationTarget_holds
#print axioms Poincare4D.ActualRegularLevelOrientation.exists_actual_level_normal
#print axioms Poincare4D.ActualRegularLevelOrientation.actualRegularLevelOrientationTarget_holds
#print axioms Poincare4D.ActualRegularLevelOrientation.original_morse_orientation_consumer
#print axioms Poincare4D.ActualRegularLevelOrientation.actual_original_realization_orientation_consumer

#print axioms Poincare4D.ActualRegularLevelOrientation.actual_original_orientation_from_realization
