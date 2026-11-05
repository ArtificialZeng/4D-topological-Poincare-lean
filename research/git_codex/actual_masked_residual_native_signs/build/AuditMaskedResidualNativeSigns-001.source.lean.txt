import MaskedResidualNativeSignsMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualMaskedResidualNativeSigns

theorem checked_raw : maskedResidualNativeSignsTarget := actual_masked_residual_native_signs

end Poincare4D.ActualMaskedResidualNativeSigns

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`MaskedResidualNativeSignsTarget,`MaskedResidualNativeSignsLiteral,
    `MaskedResidualNativeSignsConstancy,`MaskedResidualNativeSignsGerms,`MaskedResidualNativeSignsCore,`MaskedResidualNativeSignsMain,`AuditMaskedResidualNativeSigns]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditMaskedResidualNativeSigns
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
    `Poincare4D.ActualMaskedResidualNativeSigns.actual_masked_residual_native_signs]
  let targets : Array Name := #[
    `Poincare4D.ActualMaskedResidualNativeSigns.maskedResidualNativeSignsTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualMaskedResidualNativeSigns.actual_masked_residual_native_signs_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual masked-residual native signs producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact masked-residual native signs raw type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen masked-residual native signs target"
    let some li := env.find? literals[i]! | throwError "Missing full masked-residual native signs literal"
    unless (← liftTermElabM <| Meta.isDefEq li.type ti.value) do
      throwError "Changed full masked-residual native signs literal"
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
    `Poincare4D.ActualMaskedResidualNativeSigns.maskedResidualNativeSignsTarget_holds,
    `Poincare4D.ActualMaskedResidualNativeSigns.nativeCoefficient_source_eq,
    `Poincare4D.ActualMaskedResidualNativeSigns.writtenDet_continuous,
    `Poincare4D.ActualMaskedResidualNativeSigns.ball_nonzero_sign_eq,
    `Poincare4D.ActualMaskedResidualNativeSigns.continuous_nonzero_sign_eq,
    `Poincare4D.ActualMaskedResidualNativeSigns.selectedSphere_lower_germ,
    `Poincare4D.ActualMaskedResidualNativeSigns.selectedSphere_upper_germ,
    `Poincare4D.ActualMaskedResidualNativeSigns.actual_inverse_sources,
    `Poincare4D.ActualMaskedFiniteChartControl.actual_masked_finite_chart_control,
    `Poincare4D.ActualNativeChartMixedNonsingular.actual_native_chart_mixed_nonsingular,
    `Poincare4D.ActualNativeChartMixedCoefficient.actual_native_chart_mixed_coefficient,
    `Poincare4D.ActualNativeChartMixedCoefficient.nativeChartPlaneCoefficient_eq_written,
    `Poincare4D.ActualMaskedCapSphereFeet.selectedSphere_lower_value,
    `Poincare4D.ActualMaskedCapSphereFeet.selectedSphere_upper_value,
    `Poincare4D.ActualMaskedCapSphereFeet.selected_foot_deep,
    `Poincare4D.ActualSameGMixedHitContinuation.maskedParallel_smooth,
    `Poincare4D.ActualCapCoordHemisphereIdentification.hemisphere_inverse_strict,
    `Poincare4D.ActualCapCoordHemisphereIdentification.lowerHomeomorph_inverse_coordinate,
    `Poincare4D.ActualCapCoordHemisphereIdentification.upperHomeomorph_inverse_coordinate]
  for n in required do
    unless seen.contains n do throwError "Missing actual masked-residual native signs supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "OLD_CHI_E_G_Q_ACTUAL_FIXED_CHARTS_UNITS_BEFORE_ALL_PARAMETERS_TRUE_NATIVE_POINT_NONSINGULAR_WRITTEN_DERIVATIVE_C0_CONNECTED_BALL_CONSTANCY"
  liftIO <| IO.println "TRUE_HEMISPHERE_INVERSE_SOURCES_OPEN_DEEP_CAP_SOURCE_GERMS_REAL_PHYSICAL_HITS_ARBITRARY_OUTWARD_POSITIVE_FRAME_LOWER_MINUS_NU_UPPER_PLUS_NU_NOT_GLOBAL_ORIENTATION_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
