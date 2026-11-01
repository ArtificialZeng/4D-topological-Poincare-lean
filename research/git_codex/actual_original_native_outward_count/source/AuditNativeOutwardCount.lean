import NativeOutwardMain
import OriginalBandNativeCountMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeOutwardGate
theorem checked_raw : Poincare4D.ActualOriginalNativeOutwardCount.nativeOutwardFrameTarget := Poincare4D.ActualOriginalNativeOutwardCount.actual_native_outward_frame
end Poincare4D.ActualNativeOutwardGate

namespace Poincare4D.ActualNativeOutwardGate
theorem checked_full_old_contract : Poincare4D.ActualOriginalSphereIdentification.originalBandOutwardCountTarget :=
  Poincare4D.ActualOriginalSphereIdentification.originalBandNativeCount_forget
    Poincare4D.ActualOriginalSphereIdentification.actual_original_band_native_count
end Poincare4D.ActualNativeOutwardGate
open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`NativeOutwardAlgebra,`NativeOutwardDerivative,`NativeOutwardFrame,`NativeOutwardGeometry,`NativeOutwardIndex,`NativeOutwardMain,`NativeOutwardTarget,`OriginalBandNativeCountCore,`OriginalBandNativeCountMain,`OriginalBandNativeCountTarget,`AuditNativeOutwardCount]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditNativeOutwardCount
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
  let producers : Array Name := #[`Poincare4D.ActualOriginalNativeOutwardCount.actual_native_outward_frame,`Poincare4D.ActualOriginalNativeOutwardCount.actual_native_outward_index,`Poincare4D.ActualOriginalSphereIdentification.actual_original_band_native_count]
  let targets : Array Name := #[`Poincare4D.ActualOriginalNativeOutwardCount.nativeOutwardFrameTarget,`Poincare4D.ActualOriginalNativeOutwardCount.nativeOutwardIndexTarget,`Poincare4D.ActualOriginalSphereIdentification.originalBandNativeCountTarget]
  let literals : Array Name := #[`Poincare4D.ActualOriginalNativeOutwardCount.actual_native_outward_frame_literal,`Poincare4D.ActualOriginalNativeOutwardCount.actual_native_outward_index_literal,`Poincare4D.ActualOriginalSphereIdentification.actual_original_band_native_count_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals ++ #[`Poincare4D.ActualNativeOutwardGate.checked_full_old_contract]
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
  let defs : Array (Name × Array Name) := #[
    (`Poincare4D.ActualOriginalNativeOutwardCount.nativeChartColumns,
      #[`Poincare4D.TransverseSphereIntersections.chartTangentEquiv,
        `Poincare4D.ActualEndpointIntersectionCoefficients.sourcePair,
        `Poincare4D.CanonicalSphereArcNormal.canonicalNativeNormal,`mfderiv]),
    (`Poincare4D.ActualOriginalNativeOutwardCount.metricNativePair,
      #[`Poincare4D.ActualWhitneyMeetingEndpointSignComparison.cellSphereDiffeomorph,
        `Poincare4D.CanonicalSphereArcNormal.canonicalNativeNormal,`mfderiv])]
  for (n,expected) in defs do
    let some (.defnInfo ci) := env.find? n | throwError "Missing actual native definition {n}"
    let used := ci.value.getUsedConstants
    for k in expected do
      unless used.contains k do throwError "Missing real native ingredient {n}: {k}"
    for k in used do
      if k.toString.endsWith ".outwardNormalIndex" || k.toString.endsWith ".outwardChartSign" ||
          k.toString.endsWith ".actualTubeSourceIndex" || k.toString.endsWith ".tubeIncidenceDegree" then
        throwError "Assigned successful sign/count in native geometry {n}: {k}"
  liftIO <| IO.println "INTRINSIC_REAL_NATIVE_VELOCITY_CROSS_NORMAL_AND_SOURCE_DERIVATIVE_NOT_ASSIGNED_OUTWARD_SIGN_OR_ZERO"
  let required : Array Name := #[`Poincare4D.ActualOriginalNativeOutwardCount.nativeChartColumns,`Poincare4D.ActualOriginalNativeOutwardCount.radial_cross_volume,`Poincare4D.ActualOriginalNativeOutwardCount.sourceSphere_derivative_identity,`Poincare4D.ActualOriginalNativeOutwardCount.sourceSphere_inclusion_derivative,`Poincare4D.ActualOriginalNativeOutwardCount.metricNativePair,`Poincare4D.ActualOriginalNativeOutwardCount.metricNativeBasis,`Poincare4D.ActualOriginalNativeOutwardCount.metricNativeBasis_volume_positive,`Poincare4D.ActualOriginalNativeOutwardCount.chart_trivialization_self,`Poincare4D.ActualOriginalNativeOutwardCount.metricNativeBasis_orientation,`Poincare4D.ActualOriginalNativeOutwardCount.native_chart_columns_transport,`Poincare4D.ActualOriginalNativeOutwardCount.nativeOutwardFrameTarget_holds,`Poincare4D.ActualOriginalNativeOutwardCount.metric_native_normal_derivative,`Poincare4D.ActualOriginalNativeOutwardCount.native_reading_determinant,`Poincare4D.ActualOriginalNativeOutwardCount.nativeChartColumns_eq_sourcePair,`Poincare4D.ActualOriginalNativeOutwardCount.nativeOutwardIndexTarget_holds,`Poincare4D.ActualOriginalSphereIdentification.originalBandNativeCountTarget_holds,`Poincare4D.ActualOriginalSphereIdentification.originalBandNativeCount_forget,`Poincare4D.ActualOriginalSphereIdentification.originalBandOutwardCountTarget_holds,`Poincare4D.CanonicalSphereArcNormal.canonicalNativeNormal,`Poincare4D.CanonicalSphereArcNormal.canonicalNativeNormal_inclusion,`Poincare4D.CanonicalSphereArcNormal.canonicalNativeNormal_independent,`Poincare4D.CanonicalSphereArcNormal.ambient_velocity_chain,`Poincare4D.CanonicalSphereArcNormal.ambient_velocity_orthogonal,`Poincare4D.CanonicalSphereArcNormal.radialCross_norm_sq,`Poincare4D.ActualSphereHomologyOutwardComparison.actualSphereOutwardOrientation,`Poincare4D.ActualSphereHomologyOutwardComparison.outwardChartSign,`Poincare4D.ActualSphereHomologyOutwardComparison.outwardNormalIndex,`Poincare4D.ActualSphereHomologyOutwardComparison.sphereOutwardConventionTarget_holds,`Poincare4D.ActualSphereCoorientationIndex.actualCoorientedArcIndex,`Poincare4D.ActualSphereCoorientationIndex.actualNormalReading,`Poincare4D.TransverseSphereIntersections.chartTangentEquiv_eq_model]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #[]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_NATIVE_REGULAR_OUTWARD_FRAME_AND_SAME_ORIGINAL_TUBE_INDEX_FULL_ORIGINAL_BAND_ALL_OLD_FIELDS_AND_COMPLETE_NATIVE_PRESENTED_SOURCE_SUM_NOT_PRESCRIBED_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 3 LITERALS 3 STD3 {allowed}"
