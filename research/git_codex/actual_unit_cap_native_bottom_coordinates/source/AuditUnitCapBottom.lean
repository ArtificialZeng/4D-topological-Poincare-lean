import UnitCapBottomConsumer
import AuditUnitCapBottomLocal
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapBottomGate
theorem actual_chosen_raw : Poincare4D.ActualUnitCapNativeBottomCoordinates.unitCapBottomChosenTarget :=
  Poincare4D.ActualUnitCapNativeBottomCoordinates.actual_chosen_unit_cap_bottom_coordinates
theorem actual_insertion_raw : Poincare4D.ActualUnitCapNativeBottomCoordinates.unitCapBottomInsertionTarget :=
  Poincare4D.ActualUnitCapNativeBottomCoordinates.actual_unit_cap_bottom_coordinates
end Poincare4D.ActualUnitCapBottomGate
#print axioms Poincare4D.ActualUnitCapBottomGate.actual_chosen_raw
#print axioms Poincare4D.ActualUnitCapBottomGate.actual_insertion_raw

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`UnitCapBottomCore,`UnitCapBottomMain,
    `UnitCapBottomConsumer,`AuditUnitCapBottom]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (name,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditUnitCapBottom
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
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.actual_chosen_unit_cap_bottom_coordinates,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.actual_unit_cap_bottom_coordinates]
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
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.bottomSource,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.bottomPoint,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.bottomDisk,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.bottomTheta,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.bottomBaseEq,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.chartJet,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.chartJet_inverse,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.actualA,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.actualA_actual,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.actualA_inverse_actual,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.readingOperator,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.reading_kernel_source,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.reading_kernel_bottom,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.bottomQuotient,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.bottomQuotient_bijective,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.actualQ,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.actualQ_mk,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.actualQ_symm,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.local_preimage,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.local_nonnegative,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.local_physical_eq,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.multiReading_continuousAt_nonnegative,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.localQuotient,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.localQuotient_mk,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.localCoordinate_continuousOn,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.actualQ_forward_sections,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.actualA_joint,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.actualQ_inverse_joint,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.bottom_c_source,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.bottom_column_equals_A,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.actualQ_prescribed_reading,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.unitCapBottomChosenTarget_holds,
    `Poincare4D.ActualUnitCapPrescribedSection.actual_unit_cap_prescribed_section,
    `Poincare4D.ActualUnitCapPrescribedSection.plateau_native_range,
    `Poincare4D.ActualUnitCapPrescribedSection.actual_old_ray_is_literal_column,
    `Poincare4D.ActualUnitCapPrescribedSection.UnitCapPrescribedSectionData.sigma_value,
    `Poincare4D.ActualUnitCapIntegerInsertion.unitCapIntegerInsertionTarget_holds,
    `Poincare4D.ActualUnitPolarTwistPatch.physical_patch_derivative,
    `Poincare4D.ActualUnitPolarTwistPatch.UnitPolarTwistData.prescribed_normal,
    `Poincare4D.ActualIntegerFrequencyQuotient.multiReading_kernel,
    `Poincare4D.ActualIntegerFrequencyQuotient.multi_right_inverse,
    `Poincare4D.ActualIntegerFrequencyQuotient.bottom_reading_formula,
    `Poincare4D.ActualIntegerFrequencyQuotient.multiRightInverse_continuous,
    `Poincare4D.ActualNormalQuotientBundle.nativeQuotient_continuous,
    `Poincare4D.ActualNormalQuotientBundle.nativeQuotient_open,
    `Poincare4D.ActualNormalQuotientBundle.nativeQuotient_isQuotientMap,
    `Poincare4D.ActualDoublePointNormalForm.transport_apply,
    `Submodule.liftQ,
    `mfderiv_comp]
  for name in required do
    unless (env.find? name).isSome do throwError "Misnamed actual supplier {name}"
    unless seen.contains name do throwError "Missing actual supplier {name}"
    liftIO <| IO.println s!"USES {name}"
  let pairs : Array (Name × Name) := #[
    (`Poincare4D.ActualUnitCapNativeBottomCoordinates.actual_chosen_unit_cap_bottom_coordinates,
     `Poincare4D.ActualUnitCapNativeBottomCoordinates.unitCapBottomChosenTarget),
    (`Poincare4D.ActualUnitCapNativeBottomCoordinates.actual_unit_cap_bottom_coordinates,
     `Poincare4D.ActualUnitCapNativeBottomCoordinates.unitCapBottomInsertionTarget)]
  for (producer,target) in pairs do
    let some ci := env.find? producer | throwError "Missing producer {producer}"
    unless ci.type == mkConst target do throwError "Changed frozen exact target type {producer}"
    liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  let some expanded := env.find? `Poincare4D.ActualUnitCapNativeBottomCoordinates.chosen_L_Sec_bottom_expanded
    | throwError "Missing expanded SAME chosen-L contract"
  unless (← liftTermElabM <| Meta.isDefEq expanded.type
      (mkConst `Poincare4D.ActualUnitCapNativeBottomCoordinates.unitCapBottomChosenTarget)) do
    throwError "Expanded actual chosen-L output differs from frozen raw"
  liftIO <| IO.println "EXPANDED_SAME_CHOSEN_L_SEC_TRUE_NATIVE_QUOTIENT_BOTH_CONTINUITIES"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {pairs.size} STD3 {allowed}"
