import NativeSpherePositiveFrameMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeSpherePositiveFrame

theorem checked_1 : spherePositiveFrameExistsTarget := actual_sphere_positive_frame_exists

theorem checked_2 : orientedSpherePlaneCoefficientFrameInvariantTarget := actual_oriented_sphere_plane_coefficient_frame_invariant

theorem checked_3 : nativeSpherePlaneCoefficientCommonUnitTarget := actual_native_sphere_plane_coefficient_common_unit

end Poincare4D.ActualNativeSpherePositiveFrame

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`NativeSpherePositiveFrameTarget,
    `NativeSpherePositiveFrameLiteral,
    `NativeSpherePositiveFrameGeometry,
    `NativeSpherePositiveFrameCore,
    `NativeSpherePositiveFrameMain,
    `AuditNativeSpherePositiveFrame]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditNativeSpherePositiveFrame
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
    `Poincare4D.ActualNativeSpherePositiveFrame.actual_sphere_positive_frame_exists,
    `Poincare4D.ActualNativeSpherePositiveFrame.actual_oriented_sphere_plane_coefficient_frame_invariant,
    `Poincare4D.ActualNativeSpherePositiveFrame.actual_native_sphere_plane_coefficient_common_unit]
  let targets : Array Name := #[
    `Poincare4D.ActualNativeSpherePositiveFrame.spherePositiveFrameExistsTarget,
    `Poincare4D.ActualNativeSpherePositiveFrame.orientedSpherePlaneCoefficientFrameInvariantTarget,
    `Poincare4D.ActualNativeSpherePositiveFrame.nativeSpherePlaneCoefficientCommonUnitTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualNativeSpherePositiveFrame.actual_sphere_positive_frame_exists_literal,
    `Poincare4D.ActualNativeSpherePositiveFrame.actual_oriented_sphere_plane_coefficient_frame_invariant_literal,
    `Poincare4D.ActualNativeSpherePositiveFrame.actual_native_sphere_plane_coefficient_common_unit_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual native sphere positive-frame producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact native sphere positive-frame raw type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen native sphere positive-frame target"
    let some li := env.find? literals[i]! | throwError "Missing full native sphere positive-frame literal"
    unless (← liftTermElabM <| Meta.isDefEq li.type ti.value) do
      throwError "Changed full native sphere positive-frame literal"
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
    `Poincare4D.ActualNativeSpherePositiveFrame.spherePositiveFrameExistsTarget_holds,
    `Poincare4D.ActualNativeSpherePositiveFrame.orientedSpherePlaneCoefficientFrameInvariantTarget_holds,
    `Poincare4D.ActualNativeSpherePositiveFrame.nativeSpherePlaneCoefficientCommonUnitTarget_holds,
    `Poincare4D.ActualCompressionCapSign.positiveFrame,
    `Poincare4D.ActualCompressionCapSign.lift_tangent,
    `Poincare4D.ActualNativeChartMixedCoefficient.cap_reference_frame,
    `Poincare4D.ActualFixedSheetTransverseStep.NativeMixedSurjectiveOn,
    `Poincare4D.ActualNativeSpherePlaneCoefficientUnit.positive_frame_spans,
    `Poincare4D.ActualNativeChartMixedCoefficient.outwardDet_source_factor,
    `Poincare4D.ActualNativeChartMixedCoefficient.sourceFrameCoordinates,
    `Poincare4D.ActualNativeChartGlobalSignBridge.sphereNativeColumns,
    `Poincare4D.ActualNativeChartGlobalSignBridge.planeNativeColumns,
    `Poincare4D.ActualNativeChartGlobalSignBridge.orientedSpherePlaneCoefficient,
    `Poincare4D.ActualIntersectionSign.localSign_sources_pos,
    `Poincare4D.ActualNativeSpherePlaneCoefficientUnit.actual_native_sphere_plane_coefficient_unit]
  for n in required do
    unless seen.contains n do throwError "Missing actual native sphere positive-frame supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_POINTWISE_OUTWARD_POSITIVE_FRAMES_NONZERO_HEIGHT_AND_EQUATOR_TANGENT_LIFTS_NO_CONTINUOUS_CHOICE"
  liftIO <| IO.println "SAME_NATIVE_SPHERE_PLANE_HIT_POSITIVE_FRAME_CHANGE_DET_POSITIVE_COMMON_ACTUAL_UNIT_FOR_ALL_FRAMES"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 3 LITERALS 3 STD3 {allowed}"
