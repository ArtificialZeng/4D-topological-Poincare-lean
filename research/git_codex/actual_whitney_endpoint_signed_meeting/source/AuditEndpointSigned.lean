import EndpointSignedMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualWhitneyEndpointSignedGate
theorem checked_raw : Poincare4D.ActualWhitneyEndpointSignedMeeting.endpointSignedMeetingTarget := Poincare4D.ActualWhitneyEndpointSignedMeeting.actual_whitney_endpoint_signed_meeting
end Poincare4D.ActualWhitneyEndpointSignedGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`EndpointSignedMeetingTarget,`EndpointNormalReading,`EndpointForwardContinuity,`EndpointContinuity,`EndpointProjection,`EndpointNonzero,`EndpointSignTransport,`EndpointSignedCore,`EndpointSignedMain,`AuditEndpointSigned]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditEndpointSigned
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
  let producers : Array Name := #[`Poincare4D.ActualWhitneyEndpointSignedMeeting.actual_whitney_endpoint_signed_meeting]
  let targets : Array Name := #[`Poincare4D.ActualWhitneyEndpointSignedMeeting.endpointSignedMeetingTarget]
  let literals : Array Name := #[`Poincare4D.ActualWhitneyEndpointSignedMeeting.actual_whitney_endpoint_signed_meeting_literal]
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
  let required : Array Name := #[`Poincare4D.ActualWhitneyEndpointSignedMeeting.endpointSignedMeetingTarget_holds,`Poincare4D.ActualWhitneyEndpointSignedMeeting.actual_endpoint_forward_determinants_continuous,`Poincare4D.ActualWhitneyEndpointSignedMeeting.actual_endpoint_forward_determinants_ne_zero,`Poincare4D.ActualWhitneyEndpointSignedMeeting.forward_determinant_ne_zero_at_meeting,`Poincare4D.ActualWhitneyEndpointSignedMeeting.second_normal_first_slice_injective,`Poincare4D.ActualWhitneyEndpointSignedMeeting.normal_det_ne_zero_of_independent,`Poincare4D.ActualWhitneyEndpointSignedMeeting.endpoint_compatibility_iff_actual_endpoint_product,`Poincare4D.ActualWhitneyEndpointSignedMeeting.zero_endpoint_sample_product_pos,`Poincare4D.ActualWhitneyEndpointSignedMeeting.one_endpoint_sample_product_pos,`Poincare4D.ActualWhitneyEndpointSignedMeeting.canonical_second_reading_continuousAt_in_tube,`Poincare4D.ActualWhitneyEndpointSignedMeeting.forward_normal_velocity_continuousAt_in_tube,`Poincare4D.ActualWhitneyEndpointSignedMeeting.original_left_gamma_endpoints]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["paired_normal_linear_injective","ambientNormal_ker_eq_slice_range","normalSlice_derivative_injective","canonicalNativeNormal_independent","same_original_left_gamma_regular","same_original_left_arc_velocity","endpointCompatibility_iff_forward_product","preconnected_nonzero_uniform_sign","actual_zero_ratio_comparison","actual_one_ratio_comparison"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_TWO_SHEETS_ARCS_TRANSVERSE_ENDPOINTS_CANONICAL_NORMAL_NONZERO_TRUE_ENDPOINT_SIGN_IFF_NOT_GLOBAL_ORIENTED_PAIRING_OR_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
