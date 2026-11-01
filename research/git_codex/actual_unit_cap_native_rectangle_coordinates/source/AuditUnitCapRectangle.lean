import UnitCapRectangleConsumer
import AuditUnitCapRectangleLocal
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapRectangleGate
theorem actual_chosen_raw : Poincare4D.ActualUnitCapNativeRectangleCoordinates.unitCapRectangleChosenTarget :=
  Poincare4D.ActualUnitCapNativeRectangleCoordinates.actual_chosen_unit_cap_rectangle_coordinates
theorem actual_insertion_raw : Poincare4D.ActualUnitCapNativeRectangleCoordinates.unitCapRectangleInsertionTarget :=
  Poincare4D.ActualUnitCapNativeRectangleCoordinates.actual_unit_cap_rectangle_coordinates
end Poincare4D.ActualUnitCapRectangleGate
#print axioms Poincare4D.ActualUnitCapRectangleGate.actual_chosen_raw
#print axioms Poincare4D.ActualUnitCapRectangleGate.actual_insertion_raw

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`UnitCapRectangleCore,`UnitCapRectangleMain,
    `UnitCapRectangleConsumer,`AuditUnitCapRectangle]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (name,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditUnitCapRectangle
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
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.actual_chosen_unit_cap_rectangle_coordinates,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.actual_unit_cap_rectangle_coordinates]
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
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.rectSource,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.rectPoint,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.rectDisk,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.rectBaseEq,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.rectA,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.rectA_actual,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.rectA_inverse_actual,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.rect_reading_kernel,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.rectQuotient,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.rectQuotient_bijective,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.rectQ,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.rectQ_mk,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.rectQ_symm,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.rectA_joint,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.rectQ_inverse_joint,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.rectQ_forward_sections,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.rectA_bottom_compat,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.rectQ_bottom_compat,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.rect_prescribed_bottom,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.side_outside,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.side_outside_compact,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.side_germ,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.side_value,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.side_model_germ,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.side_model_reading,
    `Poincare4D.ActualUnitCapNativeRectangleCoordinates.unitCapRectangleChosenTarget_holds,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.reading_kernel_source,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.chartJet,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.localCoordinate_continuousOn,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.localCoordinate_mk,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.actual_chosen_unit_cap_bottom_coordinates,
    `Poincare4D.ActualUnitCapPrescribedSection.actual_unit_cap_prescribed_section,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.outside_germ,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.source_formula,
    `Poincare4D.ActualUnitSourceComplementRetraction.patchInterior,
    `Poincare4D.ActualUnitSourceComplementRetraction.patch_in_rectangle,
    `Poincare4D.ActualIntegerFrequencyTwistPatch.multi_fixed_germs,
    `Poincare4D.ActualIntegerFrequencyQuotient.multiReading,
    `Poincare4D.ActualIntegerFrequencyQuotient.multi_right_inverse,
    `Poincare4D.ActualIntegerFrequencyQuotient.multiRightInverse_continuous,
    `Poincare4D.ActualNormalQuotientBundle.nativeQuotient_continuous,
    `Poincare4D.ActualNormalQuotientBundle.nativeQuotient_open,
    `Poincare4D.ActualDoublePointNormalForm.transport_apply,
    `Filter.EventuallyEq.fderiv_eq,
    `Submodule.liftQ]
  for name in required do
    unless (env.find? name).isSome do throwError "Misnamed actual supplier {name}"
    unless seen.contains name do throwError "Missing actual supplier {name}"
    liftIO <| IO.println s!"USES {name}"
  let pairs : Array (Name × Name) := #[
    (`Poincare4D.ActualUnitCapNativeRectangleCoordinates.actual_chosen_unit_cap_rectangle_coordinates,
     `Poincare4D.ActualUnitCapNativeRectangleCoordinates.unitCapRectangleChosenTarget),
    (`Poincare4D.ActualUnitCapNativeRectangleCoordinates.actual_unit_cap_rectangle_coordinates,
     `Poincare4D.ActualUnitCapNativeRectangleCoordinates.unitCapRectangleInsertionTarget)]
  for (producer,target) in pairs do
    let some ci := env.find? producer | throwError "Missing producer {producer}"
    unless ci.type == mkConst target do throwError "Changed frozen exact target type {producer}"
    liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  let some expanded := env.find? `Poincare4D.ActualUnitCapNativeRectangleCoordinates.chosen_L_Sec_rectangle_expanded
    | throwError "Missing expanded SAME chosen-L contract"
  unless (← liftTermElabM <| Meta.isDefEq expanded.type
      (mkConst `Poincare4D.ActualUnitCapNativeRectangleCoordinates.unitCapRectangleChosenTarget)) do
    throwError "Expanded actual chosen-L output differs from frozen raw"
  liftIO <| IO.println "EXPANDED_SAME_L_SEC_WHOLE_RECTANGLE_ANY_BOTTOM_THREE_TRUE_SIDES"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {pairs.size} STD3 {allowed}"
