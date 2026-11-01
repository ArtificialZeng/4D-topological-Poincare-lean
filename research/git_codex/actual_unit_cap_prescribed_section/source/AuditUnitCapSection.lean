import UnitCapSectionConsumer
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapPrescribedSectionGate
theorem actual_chosen_raw : Poincare4D.ActualUnitCapPrescribedSection.unitCapPrescribedSectionChosenTarget :=
  Poincare4D.ActualUnitCapPrescribedSection.actual_chosen_unit_cap_prescribed_section
theorem actual_insertion_raw : Poincare4D.ActualUnitCapPrescribedSection.unitCapPrescribedSectionInsertionTarget :=
  Poincare4D.ActualUnitCapPrescribedSection.actual_unit_cap_prescribed_section
end Poincare4D.ActualUnitCapPrescribedSectionGate
#print axioms Poincare4D.ActualUnitCapPrescribedSectionGate.actual_chosen_raw
#print axioms Poincare4D.ActualUnitCapPrescribedSectionGate.actual_insertion_raw

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`UnitCapPrescribedSectionTarget,`UnitCapSectionGeometry,
    `UnitCapSectionRay,`UnitCapSectionCore,`UnitCapSectionMain,
    `UnitCapSectionConsumer,`AuditUnitCapSection]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (name,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditUnitCapSection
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
    `Poincare4D.ActualUnitCapPrescribedSection.actual_chosen_unit_cap_prescribed_section,
    `Poincare4D.ActualUnitCapPrescribedSection.actual_unit_cap_prescribed_section]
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
    `Poincare4D.ActualUnitCapPrescribedSection.inserted_boundary_eq,
    `Poincare4D.ActualUnitCapPrescribedSection.literal_column_native,
    `Poincare4D.ActualUnitCapPrescribedSection.old_column_not_tangent,
    `Poincare4D.ActualUnitCapPrescribedSection.footprint_circle_coordinates,
    `Poincare4D.ActualUnitCapPrescribedSection.plateau_native_derivative,
    `Poincare4D.ActualUnitCapPrescribedSection.plateau_native_range,
    `Poincare4D.ActualUnitCapPrescribedSection.outside_native_derivative,
    `Poincare4D.ActualUnitCapPrescribedSection.normal_line_hasFDerivAt,
    `Poincare4D.ActualUnitCapPrescribedSection.old_c_ray_derivative,
    `Poincare4D.ActualUnitCapPrescribedSection.actual_old_ray_is_literal_column,
    `Poincare4D.ActualUnitCapPrescribedSection.inside_column_not_tangent,
    `Poincare4D.ActualUnitCapPrescribedSection.outside_column_not_tangent,
    `Poincare4D.ActualUnitCapPrescribedSection.unitCapPrescribedSectionChosenTarget_holds,
    `Poincare4D.ActualUnitCapIntegerInsertion.unitCapIntegerInsertionTarget_holds,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.P,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.source_formula,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.source_boundary_iff,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.attaching_circle,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.plateau_germ,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.outside_germ,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.V_source,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.V_physical,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.support_in,
    `Poincare4D.ActualUnitPolarTwistPatch.UnitPolarTwistData.prescribed_normal,
    `Poincare4D.ActualUnitPolarTwistPatch.oldPrescribedRay,
    `Poincare4D.ActualUnitPolarTwistPatch.unitSource,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.markedColumn,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.markedBoundaryFrameTarget_holds,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.markedQuotientColumn_continuous,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.MarkedBoundaryFrame.sigma_value,
    `Poincare4D.ActualNormalQuotientBundle.nativeQuotient_continuous,
    `Poincare4D.ActualDoublePointNormalForm.transport_apply,
    `Poincare4D.ActualWhitneyBoundaryFraming.ActualBoundarySection,
    `IsLocalDiffeomorphAt.isInvertible_mfderiv,
    `mfderiv_comp,
    `Filter.EventuallyEq.mfderiv_eq,
    `Submodule.Quotient.mk_eq_zero]
  for name in required do
    unless (env.find? name).isSome do throwError "Misnamed actual supplier {name}"
    unless seen.contains name do throwError "Missing actual supplier {name}"
    liftIO <| IO.println s!"USES {name}"
  let pairs : Array (Name × Name) := #[
    (`Poincare4D.ActualUnitCapPrescribedSection.actual_chosen_unit_cap_prescribed_section,
     `Poincare4D.ActualUnitCapPrescribedSection.unitCapPrescribedSectionChosenTarget),
    (`Poincare4D.ActualUnitCapPrescribedSection.actual_unit_cap_prescribed_section,
     `Poincare4D.ActualUnitCapPrescribedSection.unitCapPrescribedSectionInsertionTarget)]
  for (producer,target) in pairs do
    let some ci := env.find? producer | throwError "Missing producer {producer}"
    unless ci.type == mkConst target do throwError "Changed frozen exact target type {producer}"
    liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  let some expanded := env.find? `Poincare4D.ActualUnitCapPrescribedSection.chosen_unit_cap_section_expanded
    | throwError "Missing expanded SAME chosen-L contract"
  unless (← liftTermElabM <| Meta.isDefEq expanded.type
      (mkConst `Poincare4D.ActualUnitCapPrescribedSection.unitCapPrescribedSectionChosenTarget)) do
    throwError "Expanded actual chosen-L output differs from frozen raw"
  liftIO <| IO.println "EXPANDED_SAME_CHOSEN_L_EXACT_COINDUCED_QUOTIENT_NO_NEW_FRAME"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {pairs.size} STD3 {allowed}"
