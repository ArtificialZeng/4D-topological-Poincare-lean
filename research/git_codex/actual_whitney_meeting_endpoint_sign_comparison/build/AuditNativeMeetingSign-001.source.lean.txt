import NativeMeetingEndpointCriterion
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeMeetingSignGate
theorem checked_raw : Poincare4D.ActualWhitneyMeetingEndpointSignComparison.nativeMeetingEndpointSignTarget := Poincare4D.ActualWhitneyMeetingEndpointSignComparison.actual_native_meeting_endpoint_sign_comparison
end Poincare4D.ActualNativeMeetingSignGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`NativeMeetingEndpointCriterion,`NativeMeetingFrameCoordinates,`NativeMeetingIntegerSign,`NativeMeetingMatrixAlgebra,`NativeMeetingNormalCoordinates,`NativeMeetingReadingFrame,`NativeMeetingSignCore,`NativeMeetingSignMain,`NativeMeetingSignTarget,`NativeMeetingSliceCoordinates,`NativeMeetingSourceTransport,`NativeMeetingTrueBlock,`AuditNativeMeetingSign]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditNativeMeetingSign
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
  let producers : Array Name := #[`Poincare4D.ActualWhitneyMeetingEndpointSignComparison.actual_native_meeting_endpoint_sign_comparison]
  let targets : Array Name := #[`Poincare4D.ActualWhitneyMeetingEndpointSignComparison.nativeMeetingEndpointSignTarget]
  let literals : Array Name := #[`Poincare4D.ActualWhitneyMeetingEndpointSignComparison.actual_native_meeting_endpoint_sign_comparison_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals ++ #[`Poincare4D.ActualWhitneyMeetingEndpointSignComparison.endpoint_compatibility_iff_corrected_meeting_product]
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
  let required : Array Name := #[`Poincare4D.ActualWhitneyMeetingEndpointSignComparison.nativeMeetingEndpointSignTarget_holds,`Poincare4D.ActualWhitneyMeetingEndpointSignComparison.actual_meeting_determinant_identity,`Poincare4D.ActualWhitneyMeetingEndpointSignComparison.actualReadingFrame_det,`Poincare4D.ActualWhitneyMeetingEndpointSignComparison.normal_read_tube_inverse,`Poincare4D.ActualWhitneyMeetingEndpointSignComparison.normal_read_tube_comp,`Poincare4D.ActualWhitneyMeetingEndpointSignComparison.metric_slice_derivative,`Poincare4D.ActualWhitneyMeetingEndpointSignComparison.metric_slice_represented_derivative,`Poincare4D.ActualWhitneyMeetingEndpointSignComparison.cell_source_chart_derivative,`Poincare4D.ActualWhitneyMeetingEndpointSignComparison.sourceArcMatrix_det_ne_zero,`Poincare4D.ActualWhitneyMeetingEndpointSignComparison.actual_second_sheet_vertical,`Poincare4D.ActualWhitneyMeetingEndpointSignComparison.top_block_det_after_true_vertical,`Poincare4D.ActualWhitneyMeetingEndpointSignComparison.integerSign_solve_corrections,`Poincare4D.ActualWhitneyMeetingEndpointSignComparison.source_equiv_matrix_det_ne_zero,`Poincare4D.ActualWhitneyMeetingEndpointSignComparison.ambient_equiv_matrix_det_ne_zero,`Poincare4D.ActualWhitneyMeetingEndpointSignComparison.endpoint_compatibility_iff_corrected_meeting_product,`Poincare4D.ActualWhitneyMeetingEndpointSignComparison.correctedMeetingSign_eq]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["representedSliceDerivative","secondSheetDerivative_eq_first","same_original_left_arc_velocity","canonicalNativeNormal_independent","same_original_left_gamma_regular","endpoint_compatibility_iff_actual_endpoint_product","normalBallValueDerivative","coordinateTubeDerivativeAt"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_ORIGINAL_NATIVE_MEETING_K_C_J_P_AND_CORRECTED_ENDPOINT_CRITERION_NOT_GLOBAL_OPPOSITE_PAIRING_OR_FULL_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
