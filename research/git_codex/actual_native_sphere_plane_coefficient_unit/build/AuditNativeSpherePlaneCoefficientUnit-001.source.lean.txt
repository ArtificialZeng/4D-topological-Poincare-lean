import NativeSpherePlaneCoefficientUnitMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeSpherePlaneCoefficientUnit

theorem checked_raw : nativeSpherePlaneCoefficientUnitTarget := actual_native_sphere_plane_coefficient_unit

end Poincare4D.ActualNativeSpherePlaneCoefficientUnit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`NativeSpherePlaneCoefficientUnitTarget,
    `NativeSpherePlaneCoefficientUnitLiteral,
    `NativeSpherePlaneCoefficientUnitCore,
    `NativeSpherePlaneCoefficientUnitMain,
    `AuditNativeSpherePlaneCoefficientUnit]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditNativeSpherePlaneCoefficientUnit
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
    `Poincare4D.ActualNativeSpherePlaneCoefficientUnit.actual_native_sphere_plane_coefficient_unit]
  let targets : Array Name := #[
    `Poincare4D.ActualNativeSpherePlaneCoefficientUnit.nativeSpherePlaneCoefficientUnitTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualNativeSpherePlaneCoefficientUnit.actual_native_sphere_plane_coefficient_unit_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual native sphere-plane coefficient unit producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact native sphere-plane coefficient unit raw type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen native sphere-plane coefficient unit target"
    let some li := env.find? literals[i]! | throwError "Missing full native sphere-plane coefficient unit literal"
    unless (← liftTermElabM <| Meta.isDefEq li.type ti.value) do
      throwError "Changed full native sphere-plane coefficient unit literal"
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
    `Poincare4D.ActualNativeSpherePlaneCoefficientUnit.nativeSpherePlaneCoefficientUnitTarget_holds,
    `Poincare4D.ActualNativeSpherePlaneCoefficientUnit.positive_frame_spans,
    `Poincare4D.ActualNativeSpherePlaneCoefficientUnit.native_sphere_plane_joint_det_ne_zero,
    `Poincare4D.ActualFixedSheetTransverseStep.NativeMixedSurjectiveOn,
    `Poincare4D.ActualCompressionCapSign.positiveFrame,
    `Poincare4D.ActualNativeChartMixedCoefficient.sourceFrameCoordinates,
    `Poincare4D.ActualNativeChartMixedCoefficient.outwardDet_source_factor,
    `Poincare4D.ActualLocalPairTransversality.tangentTransport_apply_native,
    `Poincare4D.ActualNativeChartGlobalSignBridge.sphereNativeColumns,
    `Poincare4D.ActualNativeChartGlobalSignBridge.planeNativeColumns,
    `Poincare4D.ActualNativeChartGlobalSignBridge.orientedSpherePlaneCoefficient,
    `Poincare4D.ActualNativeChartGlobalSignBridge.nativeOrientationCorrection_unit,
    `Poincare4D.ActualIntersectionSign.localSign_eq_one_or_neg_one]
  for n in required do
    unless seen.contains n do throwError "Missing actual native sphere-plane coefficient unit supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_NATIVE_PRODUCT_DIFFERENCE_SURJECTIVE_POSITIVE_FRAME_SPANS_SAME_PHYSICAL_TANGENT_TRANSPORT_NATIVE_JOINT_MATRIX_DET_NONZERO"
  liftIO <| IO.println "EVERY_OUTWARD_POSITIVE_FRAME_EXISTING_GLOBAL_ORIENTATION_COEFFICIENT_ONE_OR_MINUS_ONE_NO_DEEP_CAP_GERM_OR_DESIRED_DET_INPUT"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
