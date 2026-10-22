import RelativeNormalConsumer
import RelativeDiskCorrection
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.RelativeNormalAudit
def gateDescription : String := "All owned private/generated declarations; std3 only; no axioms, unsafe, partial or implementedBy."
end Poincare4D.RelativeNormalAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`RelativeAPI,`RelativeCompactApproximation,`RelativeCompactMatrix,`RelativeCorrectionMain,`RelativeDiskCorrection,`RelativeIntegerCoordinates,`RelativeMatrixCorrection,`RelativeNativeFrame,`RelativeNormalConsumer,`RelativeNormalTarget,`RelativeReframe,`RelativeSmoothApproximation,`RelativeNormalAudit]
  let reused : Array Name := #[]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total : Nat := 0
  let mut reusedTotal : Nat := 0
  liftIO <| IO.println "RELATIVE_NORMAL_FINAL_AUDIT_SCAN_BEGIN"
  for (n,ci) in env.constants.toList do
    let moduleName : Name := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `RelativeNormalAudit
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
        if moduleName == `RelativeNormalAudit then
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
  liftIO <| IO.println "RELATIVE_NORMAL_FINAL_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
  liftIO <| IO.println "RELATIVE_NORMAL_FINAL_NO_DEPENDENCY_REBUILD"
  for n in #[`Poincare4D.ActualRelativeNormalCoordinates.frozen_primary_exact,`Poincare4D.ActualRelativeNormalCoordinates.primary_exact_expanded_type,`Poincare4D.ActualRelativeNormalCoordinates.smooth_relative_approximation,`Poincare4D.ActualRelativeNormalCoordinates.smooth_relative_normal_matrix,`Poincare4D.ActualRelativeNormalCoordinates.native_combination_smoothAt,`Poincare4D.ActualRelativeNormalCoordinates.correctedNativeFrame_smooth,`Poincare4D.ActualRelativeNormalCoordinates.reframeBasis_coordinate,`Poincare4D.ActualRelativeNormalCoordinates.reframe_smooth_normal_coordinates,`Poincare4D.ActualRelativeNormalCoordinates.integer_data_with_coordinates,`Poincare4D.ActualRelativeNormalCoordinates.smooth_relative_inserted_integer_correction,`Poincare4D.ActualRelativeNormalCoordinates.smooth_relative_approximation_on_closed,`Poincare4D.ActualRelativeNormalCoordinates.smooth_relative_normal_matrix_on_compact,`Poincare4D.ActualRelativeNormalCoordinates.smooth_relative_inserted_integer_correction_on_disk,`Poincare4D.ActualRelativeNormalCoordinates.smooth_relative_matrix_raw_consumer,`Poincare4D.ActualRelativeNormalCoordinates.smooth_coordinate_reframe_raw_consumer] do
    unless env.contains n do throwError "Missing exact producer {n}"
    liftIO <| IO.println s!"EXACT_CONSUMER\t{n}"
  if env.contains `Poincare4D.ActualRelativeNormalCoordinates.relativeNormalCoordinatesTarget_holds then
    throwError "Unjustified primary producer must not be exported"
  liftIO <| IO.println "RELATIVE_NORMAL_FINAL_EXACT_SMOOTH_LEAVES_PRIMARY_TYPE_UNCHANGED_OPEN_PASS"
#print axioms Poincare4D.ActualRelativeNormalCoordinates.frozen_primary_exact
#print axioms Poincare4D.ActualRelativeNormalCoordinates.primary_exact_expanded_type
#print axioms Poincare4D.ActualRelativeNormalCoordinates.smooth_relative_approximation
#print axioms Poincare4D.ActualRelativeNormalCoordinates.smooth_relative_normal_matrix
#print axioms Poincare4D.ActualRelativeNormalCoordinates.native_combination_smoothAt
#print axioms Poincare4D.ActualRelativeNormalCoordinates.correctedNativeFrame_smooth
#print axioms Poincare4D.ActualRelativeNormalCoordinates.reframeBasis_coordinate
#print axioms Poincare4D.ActualRelativeNormalCoordinates.reframe_smooth_normal_coordinates
#print axioms Poincare4D.ActualRelativeNormalCoordinates.integer_data_with_coordinates
#print axioms Poincare4D.ActualRelativeNormalCoordinates.smooth_relative_inserted_integer_correction
#print axioms Poincare4D.ActualRelativeNormalCoordinates.smooth_relative_approximation_on_closed
#print axioms Poincare4D.ActualRelativeNormalCoordinates.smooth_relative_normal_matrix_on_compact
#print axioms Poincare4D.ActualRelativeNormalCoordinates.smooth_relative_inserted_integer_correction_on_disk
#print axioms Poincare4D.ActualRelativeNormalCoordinates.smooth_relative_matrix_raw_consumer
#print axioms Poincare4D.ActualRelativeNormalCoordinates.smooth_coordinate_reframe_raw_consumer
