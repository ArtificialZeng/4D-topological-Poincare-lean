import UnitPolarTwistMain
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitPolarTwistPatchGate
theorem actual_field_raw : Poincare4D.ActualUnitPolarTwistPatch.unitPolarTwistTarget :=
  Poincare4D.ActualUnitPolarTwistPatch.actual_unit_polar_twist_patch
end Poincare4D.ActualUnitPolarTwistPatchGate
#print axioms Poincare4D.ActualUnitPolarTwistPatchGate.actual_field_raw

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`UnitPolarTwistTarget,`UnitPolarCoordinates,`UnitPolarFitting,
    `UnitPolarPatchDifferential,`UnitPolarPrescribedRay,`UnitPolarTwistCore,
    `UnitPolarTwistMain,`AuditUnitPolarTwist]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (name,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditUnitPolarTwist
    if owned.contains m then
      let axs ← collectAxioms name
      unless axs.all allowed.contains do throwError "Nonstandard axioms {name}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Unsafe/unproved/partial/implemented owned declaration {name}"
      count := count+1
      if isPrivateName name then priv := priv+1
      if name.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {name} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  let old := `Poincare4D.ManifoldRelativeCompletion.mem_nativeInteriorChart_source
  let current := `Poincare4D.ActualNativeInteriorPair.nativeInteriorPoint
  let some oi := env.getModuleIdxFor? old | throwError "Missing exact existing completion chart"
  let some ni := env.getModuleIdxFor? current | throwError "Current native chart lost"
  unless env.header.moduleNames[oi.toNat]! == `CapPairingCompletionCharts do
    throwError "Unexpected completion chart provider"
  unless env.header.moduleNames[ni.toNat]! == `NativeInteriorCharts do
    throwError "Current native chart provider was replaced"
  let rayName := `Poincare4D.ActualUnitPolarTwistPatch.oldPrescribedRay
  let some (.defnInfo ray) := env.find? rayName | throwError "Missing literal OLD c ray"
  let rayUses := ray.value.getUsedConstants
  unless rayUses.contains `Poincare4D.ActualUnitPolarTwistPatch.unitSource do
    throwError "OLD c ray lost actual unit source parameter"
  for n in #[`Poincare4D.ClosedBoundaryTwistPatch.e1,
      `Poincare4D.ActualUnitPolarTwistPatch.pushed_e1_not_tangent,
      `Poincare4D.ActualUnitPolarTwistPatch.physicalPatch] do
    if rayUses.contains n then throwError "OLD c ray assigned a favourable model/vector {n}"
  liftIO <| IO.println "LITERAL_OLD_C_RAY_TRUE_UNIT_SOURCE_NO_ASSIGNED_NORMAL_VECTOR"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[
    `Poincare4D.ActualUnitPolarTwistPatch.actual_unit_polar_twist_patch]
  while !stack.isEmpty do
    let name := stack.back!
    stack := stack.pop
    unless seen.contains name do
      seen := seen.insert name
      let some ci := env.find? name | throwError "Unknown closure constant {name}"
      if ci.isUnsafe then throwError "Unsafe closure constant {name}"
      let values : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in values.push ci.type do
        for c in e.getUsedConstants do
          unless seen.contains c do stack := stack.push c
  let required : Array Name := #[
    `Poincare4D.ActualUnitPolarTwistPatch.centeredScale,
    `Poincare4D.ActualUnitPolarTwistPatch.unitSource,
    `Poincare4D.ActualUnitPolarTwistPatch.physicalPatch,
    `Poincare4D.ActualUnitPolarTwistPatch.physicalBaseline,
    `Poincare4D.ActualUnitPolarTwistPatch.oldPrescribedRay,
    `Poincare4D.ActualUnitPolarTwistPatch.scale_eq_affine,
    `Poincare4D.ActualUnitPolarTwistPatch.scale_smooth,
    `Poincare4D.ActualUnitPolarTwistPatch.scale_hasFDerivAt,
    `Poincare4D.ActualUnitPolarTwistPatch.scale_injective,
    `Poincare4D.ActualUnitPolarTwistPatch.scale_baseline,
    `Poincare4D.ActualUnitPolarTwistPatch.scale_ray,
    `Poincare4D.ActualUnitPolarTwistPatch.clock_cast,
    `Poincare4D.ActualUnitPolarTwistPatch.actual_baseline,
    `Poincare4D.ActualUnitPolarTwistPatch.actual_ray,
    `Poincare4D.ActualUnitPolarTwistPatch.unitSource_norm,
    `Poincare4D.ActualUnitPolarTwistPatch.unitSource_in_disk,
    `Poincare4D.ActualUnitPolarTwistPatch.unitSource_interior,
    `Poincare4D.ActualUnitPolarTwistPatch.unitSource_boundary,
    `Poincare4D.ActualUnitPolarTwistPatch.exists_actual_fit,
    `Poincare4D.ActualUnitPolarTwistPatch.actual_patch_smooth,
    `Poincare4D.ActualUnitPolarTwistPatch.actual_baseline_smooth,
    `Poincare4D.ActualUnitPolarTwistPatch.actual_patch_injective,
    `Poincare4D.ActualUnitPolarTwistPatch.actual_patch_embedding,
    `Poincare4D.ActualUnitPolarTwistPatch.chart_jet_injective,
    `Poincare4D.ActualUnitPolarTwistPatch.physical_patch_derivative,
    `Poincare4D.ActualUnitPolarTwistPatch.physical_patch_rank,
    `Poincare4D.ActualUnitPolarTwistPatch.pushed_e1_not_tangent,
    `Poincare4D.ActualUnitPolarTwistPatch.scaled_e1_not_tangent,
    `Poincare4D.ActualUnitPolarTwistPatch.rayDirection,
    `Poincare4D.ActualUnitPolarTwistPatch.rayCoordinates,
    `Poincare4D.ActualUnitPolarTwistPatch.ray_line_hasFDerivAt,
    `Poincare4D.ActualUnitPolarTwistPatch.rayCoordinates_smooth,
    `Poincare4D.ActualUnitPolarTwistPatch.rayCoordinates_hasFDerivAt,
    `Poincare4D.ActualUnitPolarTwistPatch.chartRay,
    `Poincare4D.ActualUnitPolarTwistPatch.chart_ray_derivative,
    `Poincare4D.ActualUnitPolarTwistPatch.actual_prescribed_derivative,
    `Poincare4D.ActualUnitPolarTwistPatch.actual_prescribed_normal,
    `Poincare4D.ActualUnitPolarTwistPatch.unitPolarTwistTarget_holds,
    `Poincare4D.ActualIntegerGlobalInsertion.multi_compact_fitting,
    `Poincare4D.ActualNativeTwistFitting.affine_eq,
    `Poincare4D.ActualNativeTwistFitting.affine_baseline,
    `Poincare4D.ActualNativeTwistFitting.affine_injective,
    `Poincare4D.ActualNativeTwistFitting.baseline_smooth,
    `Poincare4D.ActualIntegerFrequencyTwistPatch.multi_smooth,
    `Poincare4D.ActualIntegerFrequencyTwistPatch.multi_derivative_injective,
    `Poincare4D.ActualIntegerFrequencyTwistPatch.multi_injOn,
    `Poincare4D.ActualIntegerFrequencyTwistPatch.multi_bottom,
    `Poincare4D.ActualIntegerFrequencyQuotient.bottom_e1_not_range,
    `Poincare4D.ActualDoublePointNormalForm.transport_apply,
    `Poincare4D.ActualUnitBoundaryPolarRoom.PolarRoom.baseline,
    `Poincare4D.ActualUnitBoundaryPolarRoom.PolarRoom.prescribed_ray,
    `Poincare4D.ActualUnitBoundaryPolarRoom.PolarRoom.center_source,
    `Poincare4D.ActualUnitBoundaryPolarRoom.PolarRoom.source_values,
    `IsLocalDiffeomorphAt.isInvertible_mfderiv,
    `mfderiv_comp]
  for name in required do
    unless (env.find? name).isSome do throwError "Misnamed actual supplier {name}"
    unless seen.contains name do throwError "Missing actual supplier {name}"
    liftIO <| IO.println s!"USES {name}"
  let pairs : Array (Name × Name) := #[
    (`Poincare4D.ActualUnitPolarTwistPatch.unitPolarTwistTarget_holds,
     `Poincare4D.ActualUnitPolarTwistPatch.unitPolarTwistTarget)]
  for (producer,target) in pairs do
    let some ci := env.find? producer | throwError "Missing producer {producer}"
    unless ci.type == mkConst target do throwError "Changed frozen exact target type {producer}"
    liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {pairs.size} STD3 {allowed}"
