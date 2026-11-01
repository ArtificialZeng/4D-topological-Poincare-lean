import UnitRectangleRatioConsumer
import AuditUnitRectangleRatioLocal
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitRectangleRatioGate
theorem actual_chosen_raw : Poincare4D.ActualUnitCapNativeRectangleRatio.unitRectangleRatioChosenTarget :=
  Poincare4D.ActualUnitCapNativeRectangleRatio.actual_chosen_unit_rectangle_ratio
theorem actual_insertion_raw : Poincare4D.ActualUnitCapNativeRectangleRatio.unitRectangleRatioPrimitiveTarget :=
  Poincare4D.ActualUnitCapNativeRectangleRatio.actual_unit_rectangle_ratio
end Poincare4D.ActualUnitRectangleRatioGate
#print axioms Poincare4D.ActualUnitRectangleRatioGate.actual_chosen_raw
#print axioms Poincare4D.ActualUnitRectangleRatioGate.actual_insertion_raw

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`UnitRectangleRatioCore,`UnitRectangleRatioMain,
    `UnitRectangleRatioConsumer,`AuditUnitRectangleRatio]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (name,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditUnitRectangleRatio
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
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[
    `Poincare4D.ActualUnitCapNativeRectangleRatio.actual_chosen_unit_rectangle_ratio,
    `Poincare4D.ActualUnitCapNativeRectangleRatio.actual_unit_rectangle_ratio]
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
    `Poincare4D.ActualUnitCapNativeRectangleRatio.oldChartJet,
    `Poincare4D.ActualUnitCapNativeRectangleRatio.oldA,
    `Poincare4D.ActualUnitCapNativeRectangleRatio.old_physical_derivative,
    `Poincare4D.ActualUnitCapNativeRectangleRatio.old_baseline_range,
    `Poincare4D.ActualUnitCapNativeRectangleRatio.old_class_nonzero,
    `Poincare4D.ActualUnitCapNativeRectangleRatio.oldA_joint,
    `Poincare4D.ActualUnitCapNativeRectangleRatio.oldClass_continuous,
    `Poincare4D.ActualUnitCapNativeRectangleRatio.oldReading_nonzero,
    `Poincare4D.ActualUnitCapNativeRectangleRatio.oldReading_global,
    `Poincare4D.ActualUnitCapNativeRectangleRatio.old_bottom_column,
    `Poincare4D.ActualUnitCapNativeRectangleRatio.oldReading_bottom,
    `Poincare4D.ActualUnitCapNativeRectangleRatio.rectangleTransition,
    `Poincare4D.ActualUnitCapNativeRectangleRatio.rectangleTransition_joint,
    `Poincare4D.ActualUnitCapNativeRectangleRatio.rectangleTransition_native,
    `Poincare4D.ActualUnitCapNativeRectangleRatio.newReading_bottom,
    `Poincare4D.ActualUnitCapNativeRectangleRatio.sideA_transport,
    `Poincare4D.ActualUnitCapNativeRectangleRatio.newReading_sides,
    `Poincare4D.ActualUnitCapNativeRectangleRatio.frontier_bottom_or_sides,
    `Poincare4D.ActualUnitCapNativeRectangleRatio.frontier_new_nonzero,
    `Poincare4D.ActualUnitCapNativeRectangleRatio.frontierRatio,
    `Poincare4D.ActualUnitCapNativeRectangleRatio.frontierRatio_three_sides,
    `Poincare4D.ActualUnitCapNativeRectangleRatio.frontierRatio_bottom,
    `Poincare4D.ActualUnitCapNativeRectangleRatio.unitRectangleRatioChosenTarget_holds,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.actual_chosen_unit_cap_rectangle_coordinates,
    `Poincare4D.ActualUnitCapPrescribedSection.actual_unit_cap_prescribed_section,
    `Poincare4D.ActualUnitCapRelativeNormalMatching.actual_unit_cap_relative_normal_matching,
    `Poincare4D.ActualUnitCapPrescribedSection.actual_old_ray_is_literal_column,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.bottom_c_source,
    `Poincare4D.ActualOldBaselineNormalReading.baseline_fderiv,
    `Poincare4D.ActualOldBaselineNormalReading.e1_not_baseline_range,
    `Poincare4D.ActualUnitCapCommonOrientation.common_full_trivialization_continuous,
    `Poincare4D.ActualNormalQuotientBundle.nativeQuotient_continuous,
    `Poincare4D.ActualDoublePointNormalForm.transport_apply,
    `Filter.EventuallyEq.mfderiv_eq,
    `Poincare4D.ActualIntegerFrequencyTwistPatch.multi_fixed_germs]
  for name in required do
    unless (env.find? name).isSome do throwError "Misnamed actual supplier {name}"
    unless seen.contains name do throwError "Missing actual supplier {name}"
    liftIO <| IO.println s!"USES {name}"
  let pairs : Array (Name × Name) := #[
    (`Poincare4D.ActualUnitCapNativeRectangleRatio.actual_chosen_unit_rectangle_ratio,
     `Poincare4D.ActualUnitCapNativeRectangleRatio.unitRectangleRatioChosenTarget),
    (`Poincare4D.ActualUnitCapNativeRectangleRatio.actual_unit_rectangle_ratio,
     `Poincare4D.ActualUnitCapNativeRectangleRatio.unitRectangleRatioPrimitiveTarget)]
  for (producer,target) in pairs do
    let some ci := env.find? producer | throwError "Missing producer {producer}"
    unless ci.type == mkConst target do throwError "Changed frozen exact target type {producer}"
    liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  let some expanded := env.find? `Poincare4D.ActualUnitCapNativeRectangleRatio.chosen_actual_rectangle_ratio_expanded
    | throwError "Missing expanded SAME chosen-L contract"
  unless (← liftTermElabM <| Meta.isDefEq expanded.type
      (mkConst `Poincare4D.ActualUnitCapNativeRectangleRatio.unitRectangleRatioChosenTarget)) do
    throwError "Expanded actual chosen-L output differs from frozen raw"
  liftIO <| IO.println "EXPANDED_SAME_M_DOLD_L_SEC_MATCH_R_TRUE_FRONTIER_RATIO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {pairs.size} STD3 {allowed}"
