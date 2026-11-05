import NativeChartGlobalSignBridgeMain
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeChartGlobalSignBridgeGate
theorem checked_raw : ActualNativeChartGlobalSignBridge.nativeChartGlobalSignBridgeTarget :=
  ActualNativeChartGlobalSignBridge.actual_native_chart_global_sign_bridge
end Poincare4D.ActualNativeChartGlobalSignBridgeGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`NativeChartGlobalSignBridgeTarget,`NativeChartGlobalSignBridgeLiteral,`NativeChartGlobalSignBridgeAlgebra,`NativeChartGlobalSignBridgeChart,`NativeChartGlobalSignBridgeDictionary,`NativeChartGlobalSignBridgeGauge,`NativeChartGlobalSignBridgeCore,`NativeChartGlobalSignBridgeMain,`AuditNativeChartGlobalSignBridge]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditNativeChartGlobalSignBridge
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
    unless modules.getD m 0 > 0 do throwError "Missing actual owned module {m}"
  let producers : Array Name := #[`Poincare4D.ActualNativeChartGlobalSignBridge.actual_native_chart_global_sign_bridge]
  let targets : Array Name := #[`Poincare4D.ActualNativeChartGlobalSignBridge.nativeChartGlobalSignBridgeTarget]
  let literals : Array Name := #[`Poincare4D.ActualNativeChartGlobalSignBridge.actual_native_chart_global_sign_bridge_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer {producers[i]!}"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing exact raw {targets[i]!}"
    let expected ←liftTermElabM <| Meta.forallTelescope ti.type fun xs _ =>
      Meta.mkForallFVars xs (mkAppN (mkConst targets[i]!) xs)
    unless (←liftTermElabM <| Meta.isDefEq ci.type expected) do
      throwError "Changed EXACT complete parameterized raw producer type {producers[i]!}"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    if i < literals.size then
      let some li := env.find? literals[i]! | throwError "Missing complete literal"
      let literalExpected ←liftTermElabM <| Meta.forallTelescope ti.type fun xs _ =>
        Meta.mkForallFVars xs (mkAppN ti.value xs)
      unless (←liftTermElabM <| Meta.isDefEq li.type literalExpected) do
        throwError "Changed FULL native/source/parameter literal {literals[i]!}"
      liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let roots : Array Name := producers ++ literals
  let mut seen : Std.HashSet Name := {}
  let mut stack := roots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial actual closure {n}"
      if ci.isAxiom && !allowed.contains n then throwError "Unproved actual closure axiom {n}"
      if let some impl := Lean.Compiler.getImplementedBy? env n then
        let coreRuntime : Array Name := #[`Lean.Name.anonymous,`Lean.Name.str,`Nat.repr,`List.attachWith,`Array.foldlM]
        unless coreRuntime.contains n do throwError "Mathematical implementedBy {n}: {impl}"
        liftIO <| IO.println s!"INHERITED_RUNTIME_MAPPING {n} {impl}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[`Poincare4D.ActualNativeChartGlobalSignBridge.nativeChartGlobalSignBridgeTarget_holds,`Poincare4D.ActualNativeChartGlobalSignBridge.actualChartOrientationGauge_unit,`Poincare4D.ActualNativeChartGlobalSignBridge.actualChartMatrix_det_ne_zero,`Poincare4D.ActualNativeChartGlobalSignBridge.chartCoordinates_isInvertible,`Poincare4D.ActualNativeChartGlobalSignBridge.actual_global_coefficient_dictionary,`Poincare4D.ActualNativeChartGlobalSignBridge.native_chart_coefficient_actual_matrix,`Poincare4D.ActualNativeChartGlobalSignBridge.actual_gauge_locallyConstant,`Poincare4D.ActualNativeChartGlobalSignBridge.actual_gauge_eq_orientation_agreement,`Poincare4D.ActualNativeChartGlobalSignBridge.actual_orientation_agreement_locallyConstant,`Poincare4D.ActualNativeChartGlobalSignBridge.chartReferencePullback,`Poincare4D.ActualNativeChartGlobalSignBridge.chartReferencePullback_value,`Poincare4D.ActualNativeChartGlobalSignBridge.chartForwardFrame_det,`Poincare4D.ActualNativeChartGlobalSignBridge.native_frame_inverse_sign,`Poincare4D.ActualNativeEndpointOrientation.native_orientation_comparison,`DifferentialGeometry.Topology.Manifold.pullbackSmoothOrientation,`DifferentialGeometry.Topology.Manifold.restrictSmoothOrientation,`DifferentialGeometry.Topology.Manifold.smoothOrientation_agreement_locallyConstant,`DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph,`Poincare4D.ActualIntersectionSign.jointMatrix_ambient_mul]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some idx := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[idx.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_GLOBAL_SPHERE_PLANE_NATIVE_DERIVATIVE_COEFFICIENT_REAL_CHART_CLE_COMPUTED_GAUGE_UNIT_TRUE_SMOOTH_ORIENTATION_AGREEMENT_LOCALITY_NO_PREFERRED_CHART_CONTINUITY_OR_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {producers.size} FULL_LITERALS {literals.size} NATIVE_CHART_GLOBAL_SIGN_BRIDGE_TARGETS 1 ORIGINAL_TARGETS 0 STD3 {allowed}"
