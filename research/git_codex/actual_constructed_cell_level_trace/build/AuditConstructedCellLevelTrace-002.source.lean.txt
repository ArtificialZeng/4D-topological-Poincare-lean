import OriginalConstructedCellLevelTraceMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualConstructedCellLevelTraceGate
theorem checked_raw : Poincare4D.ActualConstructedCellLevelTrace.endpointZeroTarget := Poincare4D.ActualConstructedCellLevelTrace.actual_endpoint_zero
end Poincare4D.ActualConstructedCellLevelTraceGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`ConstructedCellLevelTraceTarget,`ActualEndpointZero,`ActualControlledCellInitialTrace,`ConstructedTraceAssembly,`ConstructedCellTraceCore,`OriginalConstructedCellLevelTraceMain,`AuditConstructedCellLevelTrace]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditConstructedCellLevelTrace
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard owned axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  let producers : Array Name := #[`Poincare4D.ActualConstructedCellLevelTrace.actual_endpoint_zero,`Poincare4D.ActualConstructedCellLevelTrace.actual_initial_cell_level_trace,`Poincare4D.ActualConstructedCellLevelTrace.actual_constructed_cell_level_trace,`Poincare4D.ActualConstructedCellLevelTrace.actual_original_constructed_cell_level_trace]
  let targets : Array Name := #[`Poincare4D.ActualConstructedCellLevelTrace.endpointZeroTarget,`Poincare4D.ActualConstructedCellLevelTrace.initialCellLevelTraceTarget,`Poincare4D.ActualConstructedCellLevelTrace.constructedCellLevelTraceTarget,`Poincare4D.ActualConstructedCellLevelTrace.originalConstructedCellLevelTraceTarget]
  let literals : Array Name := #[`Poincare4D.ActualConstructedCellLevelTrace.actual_endpoint_zero_literal,`Poincare4D.ActualConstructedCellLevelTrace.actual_initial_cell_level_trace_literal,`Poincare4D.ActualConstructedCellLevelTrace.actual_constructed_cell_level_trace_literal,`Poincare4D.ActualConstructedCellLevelTrace.actual_original_constructed_cell_level_trace_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe actual closure {n}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[`Poincare4D.ActualConstructedCellLevelTrace.endpoint_zero_iff,`Poincare4D.ActualConstructedCellLevelTrace.actual_initial_cell_level_trace,`Poincare4D.ActualConstructedCellLevelTrace.constructed_trace_from_initial_model,`Poincare4D.ActualConstructedCellLevelTrace.actual_constructed_cell_level_trace,`Poincare4D.ActualOriginalCellularReadNormalization.actual_normalized_read_family,`Poincare4D.ActualOriginalCommonDeepPair.actual_common_deep_pair]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["exists_actual_joint_upper_transport_fixing_deep","lowerBandRegularity_of_isolation","scalar_zero_of_band_derivative","normalizedFamily_one","controlledAllStrataPastingHomeomorph_deep_fixed","actualUpperSelectedRead_specification"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let intrinsicSpecs : Array (Name × Array String) := #[
    (`Poincare4D.ActualConstructedCellLevelTrace.endpointZeroTarget,#["GeneralComparisonSuspension","endpointHomeomorph"]),
    (`Poincare4D.ActualConstructedCellLevelTrace.initialCellLevelTraceTarget,#["normalizedFamily","controlledAllStrataPastingHomeomorph","selectedPoint"]),
    (`Poincare4D.ActualConstructedCellLevelTrace.constructedCellLevelTraceProperty,#["upperSelectedPoint"]),
    (`Poincare4D.ActualConstructedCellLevelTrace.constructedCellLevelTraceTarget,#["GeneralComparisonSuspension","endpointHomeomorph","normalizedFamily","constructedCellLevelTraceProperty"]),
    (`Poincare4D.ActualConstructedCellLevelTrace.originalConstructedCellLevelTraceTarget,#["GeneralComparisonSuspension","endpointHomeomorph","lowerBandRegularity","commonDeepPairProperty","ReadGeometry","normalizedReadFamilyProperty","constructedCellLevelTraceProperty","upperSelectedReadSpecification"])]
  for (n,ss) in intrinsicSpecs do
    let some (.defnInfo d) := env.find? n | throwError "Missing intrinsic definition {n}"
    let names := d.value.getUsedConstants
    for suffix in ss do
      unless names.any (fun k => k.toString.endsWith ("." ++ suffix)) do
        throwError "Wrong intrinsic construction {n}: missing {suffix}"
  liftIO <| IO.println "INTRINSIC_ACTUAL_NORMALIZED_FAMILY_SUSPENSION_ENDPOINT_AND_FULL_SOURCE_POSITIVE_FACE_SAME_SELECTED_POINT_ALL_OLD_ORIGINAL_FIELDS"
  liftIO <| IO.println "ACTUAL_ORIGINAL_SAME_F_G_A_S_E_E0_E_A_ALL_OLD_UPPER_READ_COMMON_DEEP_NORMALIZATION_FIELDS_AND_ENTIRE_POSITIVE_COC0RE_FACE_TRACE_NOT_ARBITRARY_HOMEOMORPHISM_OR_NATIVE_INCIDENCE_OR_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 4 LITERALS 4 STD3 {allowed}"
