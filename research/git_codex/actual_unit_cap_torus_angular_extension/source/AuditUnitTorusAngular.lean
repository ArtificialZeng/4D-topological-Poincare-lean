import UnitTorusAngularMain
import AuditUnitTorusAngularLocal
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitTorusAngularGate
theorem actual_raw_0 : Poincare4D.ActualUnitCapTorusAngularExtension.unitTorusAngularChosenTarget :=
  Poincare4D.ActualUnitCapTorusAngularExtension.actual_chosen_unit_torus_angular_section
theorem actual_raw_1 : Poincare4D.ActualUnitCapTorusAngularExtension.unitTorusAngularFamilyTarget :=
  Poincare4D.ActualUnitCapTorusAngularExtension.actual_unit_family_torus_angular_extension
theorem actual_raw_2 : Poincare4D.ActualUnitCapTorusAngularExtension.unitTorusAngularPrimitiveTarget :=
  Poincare4D.ActualUnitCapTorusAngularExtension.actual_unit_torus_angular_extension
end Poincare4D.ActualUnitTorusAngularGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`UnitTorusAngularFamily,`UnitTorusAngularMain,`AuditUnitTorusAngular]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (name,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditUnitTorusAngular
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
    `Poincare4D.ActualUnitCapTorusAngularExtension.actual_chosen_unit_torus_angular_section,
    `Poincare4D.ActualUnitCapTorusAngularExtension.actual_chosen_unit_torus_angular_section_literal,
    `Poincare4D.ActualUnitCapTorusAngularExtension.actual_unit_family_torus_angular_extension,
    `Poincare4D.ActualUnitCapTorusAngularExtension.actual_unit_family_torus_angular_extension_literal,
    `Poincare4D.ActualUnitCapTorusAngularExtension.actual_unit_torus_angular_extension,
    `Poincare4D.ActualUnitCapTorusAngularExtension.actual_unit_torus_angular_extension_literal]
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
    `Poincare4D.ActualUnitCapTorusAngularExtension.scaled_total_continuous,
    `Poincare4D.ActualUnitCapTorusAngularExtension.scaledBoundarySection,
    `Poincare4D.ActualUnitCapTorusAngularExtension.scaledBoundarySection_extension_iff,
    `Poincare4D.ActualUnitCapTorusAngularExtension.angular_sign_nonzero,
    `Poincare4D.ActualUnitCapTorusAngularExtension.angular_sign_square,
    `Poincare4D.ActualUnitCapTorusAngularExtension.angular_point_eq,
    `Poincare4D.ActualUnitCapTorusAngularExtension.new_angular_native_column,
    `Poincare4D.ActualUnitCapTorusAngularExtension.new_angular_native_class,
    `Poincare4D.ActualUnitCapTorusAngularExtension.angularData_of_source,
    `Poincare4D.ActualUnitCapTorusAngularExtension.unitTorusAngularChosenTarget_holds,
    `Poincare4D.ActualUnitCapTorusAngularExtension.unitTorusAngularFamilyTarget_holds,
    `Poincare4D.ActualUnitCapTorusAngularExtension.unitTorusAngularPrimitiveTarget_holds,
    `Poincare4D.ActualOriginalMarkedTorusLongitude.angular_curve_native,
    `Poincare4D.ActualOriginalMarkedTorusLongitude.original_beta_angular_sign,
    `Poincare4D.ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus,
    `Poincare4D.ActualCassonMarkedNullityNextSpec.unit_mem_annulus,
    `Poincare4D.ActualUnitCapRelativeIntegerChange.actual_unit_relative_integer_family,
    `Poincare4D.ActualUnitCapRelativeIntegerChange.actual_unit_prescribed_section_repair,
    `Poincare4D.ActualUnitCapRelativeIntegerChange.UnitRelativeIntegerData.repaired_section,
    `Poincare4D.ActualUnitCapPrescribedSection.UnitCapPrescribedSectionData.boundary_eq,
    `Poincare4D.ActualUnitCapPrescribedSection.UnitCapPrescribedSectionData.sigma_value,
    `Poincare4D.ActualUnitTotalTrivializationBridge.continuous_full_trivialization_snd_comp,
    `Poincare4D.ActualWhitneyBoundaryFraming.HasNonzeroExtension]
  for name in required do
    unless (env.find? name).isSome do throwError "Misnamed actual supplier {name}"
    unless seen.contains name do throwError "Missing actual supplier {name}"
    liftIO <| IO.println s!"USES {name}"
  let pairs : Array (Name × Name) := #[
    (`Poincare4D.ActualUnitCapTorusAngularExtension.actual_chosen_unit_torus_angular_section,
     `Poincare4D.ActualUnitCapTorusAngularExtension.unitTorusAngularChosenTarget),
    (`Poincare4D.ActualUnitCapTorusAngularExtension.actual_unit_family_torus_angular_extension,
     `Poincare4D.ActualUnitCapTorusAngularExtension.unitTorusAngularFamilyTarget),
    (`Poincare4D.ActualUnitCapTorusAngularExtension.actual_unit_torus_angular_extension,
     `Poincare4D.ActualUnitCapTorusAngularExtension.unitTorusAngularPrimitiveTarget)]
  for (producer,target) in pairs do
    let some ci := env.find? producer | throwError "Missing producer {producer}"
    unless ci.type == mkConst target do throwError "Changed frozen exact target type {producer}"
    liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  for (producer,target) in pairs do
    let literal := producer.appendAfter "_literal"
    let some expanded := env.find? literal | throwError "Missing literal original contract"
    unless (← liftTermElabM <| Meta.isDefEq expanded.type (mkConst target)) do
      throwError "Expanded original SAME-data contract differs from frozen raw"
    liftIO <| IO.println s!"LITERAL {literal} {target}"
  if seen.contains `Poincare4D.ActualOriginalMarkedTorusLongitude.original_angular_column ||
      seen.contains `Poincare4D.ActualOriginalMarkedTorusLongitude.originalMarkedTorusLongitudeTarget_holds then
    throwError "New cap route must not call old M-based angular theorem"
  liftIO <| IO.println "EXACT_SAME_SEC_NO_MNEW_THREE_RAW_THREE_LITERAL_ACTUAL_EXTENSION"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {pairs.size} STD3 {allowed}"
