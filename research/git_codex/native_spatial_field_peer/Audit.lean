import ActualSpatialFamilyField
import Lean

/- Independent bounded acceptance gate, not a proof of a flow or product. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[
    `Poincare4D.NativeEndHorizontalSeed.horizontalLift_smoothAt,
    `Poincare4D.NativeEndHorizontalSeed.horizontalLift_height_rate,
    `Poincare4D.NativeEndHorizontalSeed.pullback_horizontal_face_rate,
    `Poincare4D.NativeEndHorizontalSeed.exists_product_end_horizontal_seed,
    `Poincare4D.NativeEndHorizontalSeed.exists_bottom_joint_horizontal_seed,
    `Poincare4D.NativeEndHorizontalSeed.exists_top_joint_horizontal_seed,
    `Poincare4D.LocalSpatialFieldNormalization.horizontal_lift_smoothOn,
    `Poincare4D.LocalSpatialFieldNormalization.spatialRate_smoothOn,
    `Poincare4D.LocalSpatialFieldNormalization.exists_local_normalization,
    `Poincare4D.LocalSpatialFieldNormalization.normalizedField_height_zero,
    `Poincare4D.NativeComparisonTransport.spatial_rate,
    `Poincare4D.NativeComparisonTransport.glue_compact_fields_with_constraints,
    `Poincare4D.ActualGlobalSpatialFamilyField.spatial_family_field_of_local_inputs,
    `Poincare4D.ActualFullRegularJointFamily.exists_actual_full_regular_normalized_family,
    `Poincare4D.ActualUnconditionalSpatialFamilyField.bottom_local_spatial_field,
    `Poincare4D.ActualUnconditionalSpatialFamilyField.top_local_spatial_field,
    `Poincare4D.ActualUnconditionalSpatialFamilyField.exists_actual_spatial_family_field]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for n in targets do
    let ci ← getConstInfo n
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms in {n}: {axs}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unexpected axiom/unsafe/partial/implementedBy: {n}"
    liftIO <| IO.println s!"PEER_GATE\t{n}\t{axs}"
  liftIO <| IO.println s!"PEER_GATE_COUNT\t{targets.size}"

#check @Poincare4D.ActualUnconditionalSpatialFamilyField.exists_actual_spatial_family_field
#print axioms Poincare4D.ActualUnconditionalSpatialFamilyField.exists_actual_spatial_family_field
#print Poincare4D.NativeComparisonTransport.SpatialFamilyField
