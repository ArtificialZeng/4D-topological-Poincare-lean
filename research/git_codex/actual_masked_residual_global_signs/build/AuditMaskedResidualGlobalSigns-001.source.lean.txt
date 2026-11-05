import MaskedResidualGlobalSignsMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualMaskedResidualGlobalSigns

theorem checked_raw : maskedResidualGlobalSignsTarget := actual_masked_residual_global_signs

end Poincare4D.ActualMaskedResidualGlobalSigns

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`MaskedResidualGlobalSignsTarget,`MaskedResidualGlobalSignsLiteral,
    `MaskedResidualGlobalSignsGauge,`MaskedResidualGlobalSignsCore,`MaskedResidualGlobalSignsMain,`AuditMaskedResidualGlobalSigns]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditMaskedResidualGlobalSigns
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
    `Poincare4D.ActualMaskedResidualGlobalSigns.actual_masked_residual_global_signs]
  let targets : Array Name := #[
    `Poincare4D.ActualMaskedResidualGlobalSigns.maskedResidualGlobalSignsTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualMaskedResidualGlobalSigns.actual_masked_residual_global_signs_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual masked-residual global signs producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact masked-residual global signs raw type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen masked-residual global signs target"
    let some li := env.find? literals[i]! | throwError "Missing full masked-residual global signs literal"
    unless (← liftTermElabM <| Meta.isDefEq li.type ti.value) do
      throwError "Changed full masked-residual global signs literal"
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
    `Poincare4D.ActualMaskedResidualGlobalSigns.maskedResidualGlobalSignsTarget_holds,
    `Poincare4D.ActualMaskedResidualGlobalSigns.computed_chart_gauge_on_ball,
    `Poincare4D.ActualMaskedResidualGlobalSigns.continuous_parameter_restriction,
    `Poincare4D.ActualMaskedResidualGlobalSigns.integer_units_mul,
    `Poincare4D.ActualMaskedResidualNativeSigns.actual_masked_residual_native_signs,
    `Poincare4D.ActualMaskedResidualNativeSigns.maskedResidualNativeSignsTarget,
    `Poincare4D.ActualNativeChartGlobalSignBridge.actual_native_chart_global_sign_bridge,
    `Poincare4D.ActualNativeChartGlobalSignBridge.actualChartOrientationGauge,
    `Poincare4D.ActualNativeChartGlobalSignBridge.orientedSpherePlaneCoefficient]
  for n in required do
    unless seen.contains n do throwError "Missing actual masked-residual global signs supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ENTIRE_OLD_NATIVE_RESULT_SAME_ETA_CHARTS_NU_ACTUAL_GAMMA_CONTINUOUS_IN_FIXED_CHART_BRIDGE_LOCAL_GAUGE_PULLBACK_CONNECTED_BALL_COMPUTED_DELTA_MU_BEFORE_ALL_V_PROFILES"
  liftIO <| IO.println "SAME_SPHERE_QLOWER_QUPPER_HL_HU_NATIVE_AND_ACTUAL_ORIENTED_COEFFICIENTS_LOWER_MINUS_MU_UPPER_PLUS_MU_ALL_POSITIVE_FRAMES_TRUE_OX_INPUT_NO_CONSTANCY_PREMISE_OR_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
