import ClosedPatchFinal
import AuditClosedCP1
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`AuditClosedCP1, `ClosedPatchFinal, `ClosedPatchTarget, `PatchActualQuotient, `PatchCP1, `PatchCP2, `PatchCutoff, `PatchDifferential, `PatchEmbedding, `PatchGeometry, `PatchIncidence, `PatchNormalZero, `PatchQuotient, `PatchReadingSmooth, `PatchZeroDifferential, `AuditClosedPatch]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditClosedPatch
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditClosedPatch
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditClosedCP1 && m != `AuditClosedPatch then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,c) in #[
    (`Poincare4D.ClosedBoundaryTwistPatch.exact_geometry_consumer,`Poincare4D.ClosedBoundaryTwistPatch.completePatchGeometryTarget_holds),
    (`Poincare4D.ClosedBoundaryTwistPatch.exact_normal_zero_consumer,`Poincare4D.ClosedBoundaryTwistPatch.actualNormalZeroTarget_holds),
    (`Poincare4D.ClosedBoundaryTwistPatch.shared_parameter_raw_consumer,`Poincare4D.ClosedBoundaryTwistPatch.unique_quotient_zero),
    (`Poincare4D.ClosedBoundaryTwistPatch.shared_parameter_raw_consumer,`Poincare4D.ClosedBoundaryTwistPatch.sheet_incidence),
    (`Poincare4D.ClosedBoundaryTwistPatch.shared_parameter_raw_consumer,`Poincare4D.ClosedBoundaryTwistPatch.quotient_coordinates_actual),
    (`Poincare4D.ClosedBoundaryTwistPatch.shared_parameter_raw_consumer,`Poincare4D.ClosedBoundaryTwistPatch.section_derivative),
    (`Poincare4D.ClosedBoundaryTwistPatch.unique_quotient_zero,`Poincare4D.ClosedBoundaryTwistPatch.no_transition_zero),
    (`Poincare4D.ClosedBoundaryTwistPatch.no_transition_zero,`Poincare4D.ClosedBoundaryTwistPatch.amplitude_deriv_le)] do
    let some (.thmInfo info) := env.find? n | throwError "Missing actual producer: {n}"
    unless info.value.getUsedConstants.contains c do throwError "Missing actual dependency: {n}, {c}"
  for (n,m) in #[
    (`Poincare4D.EndpointFlatTwistStrip.crossing_parameter,`FlatScalar),
    (`Poincare4D.EndpointFlatTwistStrip.flatTime,`EndpointFlatTarget),
    (`Poincare4D.ActualBoundaryTwistStrip.cosine_zero_in_unit,`StripIncidence)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Supplier shadowed {n}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "CLOSED_PATCH_FULL_CP1_CP2_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "SHARED_PARAMETER_EXACT_RAW_CONSUMER_PASS"
  liftIO <| IO.println "NO_LOCAL_DEGREE_GLOBAL_INTEGER_OR_ORIGINAL_DISK_INSERTION_CLAIM"
