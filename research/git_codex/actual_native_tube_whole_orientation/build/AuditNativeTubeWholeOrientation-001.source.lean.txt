import NativeTubeWholeOrientationMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeTubeWholeOrientation

theorem checked_full_raw : Poincare4D.ActualNativeTubeRoleCoefficient.nativeTubeOutwardOrientationTarget := actual_native_tube_whole_orientation

end Poincare4D.ActualNativeTubeWholeOrientation

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`NativeTubeWholeOrientationCore,`NativeTubeWholeOrientationMain,`AuditNativeTubeWholeOrientation]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditNativeTubeWholeOrientation
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard owned axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      if let .thmInfo _ := ci then
        if (←liftTermElabM <| Meta.isDefEq ci.type
            (mkConst `Poincare4D.ActualNativeTubeRoleCoefficient.nativeTubeRoleThomTarget)) then
          throwError "Stronger Thom target remains unproved and is not accepted here: {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  let producer := `Poincare4D.ActualNativeTubeWholeOrientation.actual_native_tube_whole_orientation
  let target := `Poincare4D.ActualNativeTubeRoleCoefficient.nativeTubeOutwardOrientationTarget
  let literal := `Poincare4D.ActualNativeTubeWholeOrientation.actual_native_tube_whole_orientation_literal
  let some ci := env.find? producer | throwError "Missing actual producer"
  unless ci.type == mkConst target do throwError "Changed exact frozen producer type"
  let some (.defnInfo ti) := env.find? target | throwError "Missing frozen full raw"
  let some li := env.find? literal | throwError "Missing complete literal"
  unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed complete literal"
  liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  liftIO <| IO.println s!"LITERAL {literal} {target}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[producer,literal]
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
  for n in #[`Poincare4D.ActualNativeTubeRoleCoefficient.actual_native_fixed_normal_orientation,
      `Poincare4D.ActualNativeTubeRoleCoefficient.actual_native_tube_role_coefficient] do
    if seen.contains n then throwError "Whole-source proof unexpectedly wraps fixed-normal/global-role theorem {n}"
  let required : Array Name := #[
    `Poincare4D.ActualNativeTubeWholeOrientation.nativeTubeOutwardOrientationTarget_holds,
    `Poincare4D.ActualNativeTubeWholeOrientation.actual_normal_ball_preconnected,
    `Poincare4D.ActualNativeTubeWholeOrientation.actual_normal_sphere_product_preconnected,
    `Poincare4D.ActualNativeTubeRoleCoefficient.actual_source_sphere_preconnected,
    `Poincare4D.ActualNativeTubeRoleCoefficient.actual_native_correction_orientation_dictionary,
    `Poincare4D.ActualNativeTubeRoleCoefficient.actual_product_orientation_agreement_locallyConstant,
    `Poincare4D.ActualNativeTubeRoleCoefficient.nativeTubeOutwardCorrection_unit]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["isPreconnected_ball","cellSphereDiffeomorph","smoothOrientation_agreement_locallyConstant","productOrientation"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "EXACT_OLD_FROZEN_WHOLE_NORMAL_PRODUCT_CORRECTION_ONE_DELTA_BEFORE_ALL_NORMALS_AND_SOURCE_POINTS_LITERAL_WHOLE_SOURCE_PRECONNECTED_GENUINE_SMOOTH_PRODUCT_PULLBACK_ORIENTATION_DICTIONARY"
  liftIO <| IO.println "WHOLE_CORRECTION_ONLY_NOT_TARGET_LOCAL_HOMOLOGY_MU_E_B_CONSTANCY_THOM_ROW_COLUMN_FACTORIZATION_FULL_C2_BASIS_VANISHING_WHITNEY_FRAMING_DET_CASSON_CANCELLATION_ORIGINAL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
