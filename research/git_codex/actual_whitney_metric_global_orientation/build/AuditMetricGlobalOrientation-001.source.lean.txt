import OriginalBandMetricGlobalConsumer
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualMetricGlobalOrientationGate
theorem checked_raw : Poincare4D.ActualWhitneyMetricGlobalOrientation.metricGlobalOrientationTarget := Poincare4D.ActualWhitneyMetricGlobalOrientation.actual_whitney_metric_global_orientation
end Poincare4D.ActualMetricGlobalOrientationGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`LegacyEndpointSignTransportCompat,`MetricGlobalCoefficients,`MetricGlobalConstancy,`MetricGlobalCorrection,`MetricGlobalMain,`OriginalBandMetricGlobalConsumer,`MetricGlobalOrientationTarget,`MetricGlobalSourceMatrices,`AuditMetricGlobalOrientation]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditMetricGlobalOrientation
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
  let producers : Array Name := #[`Poincare4D.ActualWhitneyMetricGlobalOrientation.actual_whitney_metric_global_orientation]
  let targets : Array Name := #[`Poincare4D.ActualWhitneyMetricGlobalOrientation.metricGlobalOrientationTarget]
  let literals : Array Name := #[`Poincare4D.ActualWhitneyMetricGlobalOrientation.actual_whitney_metric_global_orientation_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals ++ #[`Poincare4D.ActualWhitneyMetricGlobalOrientation.original_band_metric_global_coefficient_consumer]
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
  let required : Array Name := #[`Poincare4D.ActualWhitneyMetricGlobalOrientation.original_band_metric_global_coefficient_consumer,`Poincare4D.ActualWhitneyMetricGlobalOrientation.metricGlobalOrientationTarget_holds,`Poincare4D.ActualWhitneyMetricGlobalOrientation.left_framed_matrix_eq_native,`Poincare4D.ActualWhitneyMetricGlobalOrientation.right_framed_matrix_eq_native,`Poincare4D.ActualWhitneyMetricGlobalOrientation.rightSourceFrame_eq_native,`Poincare4D.ActualWhitneyMetricGlobalOrientation.native_joint_det_eq_actual,`Poincare4D.ActualWhitneyMetricGlobalOrientation.native_coefficient_eq_actual,`Poincare4D.ActualWhitneyMetricGlobalOrientation.global_metric_coefficient_eq_native,`Poincare4D.ActualWhitneyMetricGlobalOrientation.right_source_matrix_det_ne_zero,`Poincare4D.ActualWhitneyMetricGlobalOrientation.global_metric_coefficient_unit,`Poincare4D.ActualWhitneyMetricGlobalOrientation.metric_correction_conversion,`Poincare4D.ActualWhitneyMetricGlobalOrientation.metric_correction_eq_native,`Poincare4D.ActualWhitneyMetricGlobalOrientation.global_metric_correction_endpoints,`Poincare4D.ActualWhitneyMetricGlobalOrientation.common_metric_correction_conversion,`Poincare4D.ActualWhitneyMetricGlobalOrientation.compatibility_iff_global_metric_sum_zero]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["originalBandSphereIndexTarget_holds","twoSheetGermIndexTarget_holds","nativeEndpointOrientationConstancyTarget_holds","auxiliary_orientation_sign_locallyConstant","actual_meeting_determinant_identity","sourceArcMatrix_det_ne_zero","metric_slice_represented_derivative","cell_source_chart_derivative","chartTangentEquiv_eq_model","jointMatrix_source_det","secondSheetDerivative_eq_first","corrected_endpoint_coefficient_conversion","originalEndpointIntersectionTarget_holds","endpoint_compatibility_iff_actual_endpoint_product"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "TRUE_METRIC_AND_NATIVE_GLOBAL_ORIENTED_ENDPOINT_COEFFICIENTS_COMMON_CORRECTION_NO_ORIGINAL_INCIDENCE_VANISHING_OR_FULL_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
