import TwistGeometryConsumer
import Lean
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.TwistGeometryAudit
def gateDescription : String := "All owned private/generated declarations; std3 only; no axioms, unsafe, partial or implementedBy."
end Poincare4D.TwistGeometryAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`ActualRelativeGerms,`CutoffObstruction,`TwistGeometryAudit,`TwistGeometryConsumer,`TwistGeometryObstruction,`TwistGeometryTarget]
  let reused : Array Name := #[]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut counts : NameMap Nat := {}
  let mut total : Nat := 0
  let mut reusedTotal : Nat := 0
  liftIO <| IO.println "TWIST_GEOMETRY_FINAL_AUDIT_SCAN_BEGIN"
  for (n,ci) in env.constants.toList do
    let moduleName : Name := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `TwistGeometryAudit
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
        if moduleName == `TwistGeometryAudit then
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
  liftIO <| IO.println "TWIST_GEOMETRY_FINAL_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
  liftIO <| IO.println "TWIST_GEOMETRY_FINAL_NO_DEPENDENCY_REBUILD"
  for n in #[`Poincare4D.ActualRelativeTwistGeometry.replacement_ne_uncut_at_negative_edge,`Poincare4D.ActualRelativeTwistGeometry.not_replacement_full_V_patch,`Poincare4D.ActualRelativeTwistGeometry.no_literal_relative_geometry,`Poincare4D.ActualRelativeTwistGeometry.requested_target_impossible,`Poincare4D.ActualRelativeTwistGeometry.frozen_target_expanded_type,`Poincare4D.ActualRelativeTwistGeometry.expanded_raw_obstruction,`Poincare4D.ActualRelativeTwistGeometry.negative_edge_outside_lens,`Poincare4D.ActualRelativeTwistGeometry.outside_relative_in_unchanged,`Poincare4D.ActualRelativeTwistGeometry.replacement_entire_outside_germ,`Poincare4D.ActualRelativeTwistGeometry.replacement_patch_nonnegative,`Poincare4D.ActualRelativeTwistGeometry.replacement_sheet_coordinates_nonnegative] do
    unless env.contains n do throwError "Missing exact checkpoint {n}"
    liftIO <| IO.println s!"EXACT_CONSUMER\t{n}"
  if env.contains `Poincare4D.ActualRelativeTwistGeometry.actualRelativeTwistGeometryTarget_holds then
    throwError "Incompatible frozen primary must not be exported as proved"
  liftIO <| IO.println "TWIST_GEOMETRY_FINAL_EXACT_RAW_OBSTRUCTION_PRIMARY_NOT_PRODUCED_PASS"
#print axioms Poincare4D.ActualRelativeTwistGeometry.requested_target_impossible
#print axioms Poincare4D.ActualRelativeTwistGeometry.expanded_raw_obstruction
#print axioms Poincare4D.ActualRelativeTwistGeometry.replacement_entire_outside_germ
