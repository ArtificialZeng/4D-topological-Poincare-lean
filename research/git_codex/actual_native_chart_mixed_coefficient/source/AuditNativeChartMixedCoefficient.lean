import NativeChartMixedCoefficientMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeChartMixedCoefficient

theorem checked_raw : nativeChartMixedCoefficientTarget := actual_native_chart_mixed_coefficient

end Poincare4D.ActualNativeChartMixedCoefficient

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`NativeChartMixedCoefficientTarget,`NativeChartMixedCoefficientLiteral,
    `NativeChartMixedCoefficientFrames,`NativeChartMixedCoefficientCore,`NativeChartMixedCoefficientMain,`AuditNativeChartMixedCoefficient]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditNativeChartMixedCoefficient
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
  let producers : Array Name := #[
    `Poincare4D.ActualNativeChartMixedCoefficient.actual_native_chart_mixed_coefficient]
  let targets : Array Name := #[
    `Poincare4D.ActualNativeChartMixedCoefficient.nativeChartMixedCoefficientTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualNativeChartMixedCoefficient.actual_native_chart_mixed_coefficient_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual native-chart mixed coefficient producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact native-chart mixed coefficient raw type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen native-chart mixed coefficient target"
    let some li := env.find? literals[i]! | throwError "Missing full native-chart mixed coefficient literal"
    unless (← liftTermElabM <| Meta.isDefEq li.type ti.value) do
      throwError "Changed full native-chart mixed coefficient literal"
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
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial actual closure {n}"
      if let some imp := Lean.Compiler.getImplementedBy? env n then
        let coreRuntime : Array Name := #[`Lean.Name.anonymous,`Lean.Name.str,`Nat.repr,`List.attachWith,`Array.foldlM]
        unless coreRuntime.contains n do throwError "Replaced mathematical closure {n} {imp}"
        liftIO <| IO.println s!"INHERITED_CORE_IMPLEMENTATION {n} {imp}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualNativeChartMixedCoefficient.nativeChartMixedCoefficientTarget_holds,
    `Poincare4D.ActualNativeChartMixedCoefficient.chart_tangentTransport,
    `Poincare4D.ActualNativeChartMixedCoefficient.nativeChartPlaneSecond_eq_first,
    `Poincare4D.ActualNativeChartMixedCoefficient.nativeChartPlaneFirst_eq_fderiv,
    `Poincare4D.ActualNativeChartMixedCoefficient.nativeChartPlaneCoefficient_eq_written,
    `Poincare4D.ActualNativeChartMixedCoefficient.nativeChartSphereFirst_cap_germ,
    `Poincare4D.ActualNativeChartMixedCoefficient.nativeChartSphereSecond_eq_plane,
    `Poincare4D.ActualNativeChartMixedCoefficient.nativeChartSphereFrameCoefficient_cap,
    `Poincare4D.ActualNativeChartMixedCoefficient.capCoordinateFrame_det_sign,
    `Poincare4D.ActualNativeChartMixedCoefficient.coordinate_outward_cross,
    `Poincare4D.ActualNativeChartMixedCoefficient.cap_reference_frame,
    `Poincare4D.ActualCompressionCapSign.paired_positive_frames,
    `Poincare4D.ActualCompressionCapSign.capD_of_X,
    `Poincare4D.ActualCompressionCapSign.capD_of_Y,
    `Poincare4D.ActualCompressionHemisphereRank.original_capCoord_native_derivative,
    `Poincare4D.ActualCompressionCapSign.cap_germ_derivative,
    `Poincare4D.ActualIntersectionSign.localSign_sources_pos,
    `Poincare4D.ActualIntersectionSign.localSign_first_reversing,
    `Poincare4D.ActualImmersionSelfPairs.tangentTransport]
  for n in required do
    unless seen.contains n do throwError "Missing actual native-chart mixed coefficient supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_NATIVE_MFDERIV_FIXED_PARTIAL_CHART_SAME_PHYSICAL_FIBER_TRANSPORT_WRITTEN_FRECHET_BRIDGE"
  liftIO <| IO.println "ARBITRARY_OUTWARD_POSITIVE_NATIVE_SPHERE_FRAME_REAL_CAP_GERM_LOWER_MINUS_UPPER_PLUS_NOT_PHYSICAL_REFLECTION_GLOBAL_ORIENTATION_WHITNEY"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
