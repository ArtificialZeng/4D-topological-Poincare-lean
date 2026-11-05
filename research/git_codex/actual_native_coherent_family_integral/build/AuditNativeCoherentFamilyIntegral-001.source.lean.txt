import NativeCoherentFamilyColumnSumMain
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeCoherentFamilyIntegral.Gate
theorem checked_raw : Poincare4D.ActualNativeCoherentFamilyIntegral.nativeCoherentFamilyIntegralTarget := Poincare4D.ActualNativeCoherentFamilyIntegral.actual_native_coherent_family_integral
end Poincare4D.ActualNativeCoherentFamilyIntegral.Gate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`NativeCoherentFamilyIntegralTarget,`NativeCoherentFamilyIntegralCore,`NativeCoherentFamilyIntegralMain,`NativeCoherentFamilyColumnSumTarget,`NativeCoherentFamilyColumnSumCore,`NativeCoherentFamilyColumnSumMain,`AuditNativeCoherentFamilyIntegral]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditNativeCoherentFamilyIntegral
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
  let producers : Array Name := #[`Poincare4D.ActualNativeCoherentFamilyIntegral.actual_native_coherent_family_integral,`Poincare4D.ActualNativeCoherentFamilyIntegral.actual_native_coherent_family_column_sum]
  let targets : Array Name := #[`Poincare4D.ActualNativeCoherentFamilyIntegral.nativeCoherentFamilyIntegralTarget,`Poincare4D.ActualNativeCoherentFamilyIntegral.nativeCoherentFamilyColumnSumTarget]
  let literals : Array Name := #[`Poincare4D.ActualNativeCoherentFamilyIntegral.actual_native_coherent_family_integral_literal,`Poincare4D.ActualNativeCoherentFamilyIntegral.actual_native_coherent_family_column_sum_literal]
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
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial actual closure {n}"
      if let some impl := Lean.Compiler.getImplementedBy? env n then
        let provider : Name := match env.getModuleIdxFor? n with
          | some i => env.header.moduleNames[i.toNat]!
          | none => `AuditNativeCoherentFamilyIntegral
        let legitimate : Array (String × String) := #[
          ("Lean.Name.anonymous","Lean.Name.anonymous._override"),
          ("Lean.Name.str","Lean.Name.str._override"),
          ("Nat.repr","Nat.reprFast"),
          ("List.attachWith","_private.Init.Data.List.Attach.0.List.attachWithImpl"),
          ("Array.foldlM","Array.foldlMUnsafe")]
        unless legitimate.contains (n.toString,impl.toString) &&
            (provider.toString.startsWith "Init." || provider.toString.startsWith "Lean.") do
          throwError "Unaccepted implementedBy in actual closure {provider}: {n}: {impl}"
        liftIO <| IO.println s!"INHERITED_CORE_IMPLEMENTATION {provider} {n} {impl}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  for n in #[`Poincare4D.ActualNativeTubeRoleReadCoefficient.nativeTubeRoleReadCoefficientTarget_holds,
      `Poincare4D.ActualNativeTubeRoleReadCoefficient.actual_native_tube_role_read_coefficient,
      `Poincare4D.ActualNativeTubeRoleCoefficient.actual_native_tube_role_coefficient,
      `Poincare4D.ActualNativeTubeUniformLocalThom.actual_native_tube_uniform_local_thom,
      `Poincare4D.ActualNativeTubeRoleCoefficient.nativeTubeRoleCoefficient_of_Thom] do
    if seen.contains n then throwError "Family integral proof wraps arbitrary pair coefficient/generator choice {n}"
  let forgets : Array (Name × Name × Name) := #[
    (`Poincare4D.ActualNativeCoherentFamilyIntegral.native_family_integral_forget_degree,
      `Poincare4D.ActualNativeCoherentFamilyIntegral.nativeCoherentFamilyIntegralTarget,
      `Poincare4D.ActualNativeCoherentFamilySigns.nativeCoherentFamilyDegreeTarget),
    (`Poincare4D.ActualNativeCoherentFamilyIntegral.native_family_column_sum_forget_integral,
      `Poincare4D.ActualNativeCoherentFamilyIntegral.nativeCoherentFamilyColumnSumTarget,
      `Poincare4D.ActualNativeCoherentFamilyIntegral.nativeCoherentFamilyIntegralTarget),
    (`Poincare4D.ActualNativeCoherentFamilyIntegral.native_family_column_sum_forget_degree,
      `Poincare4D.ActualNativeCoherentFamilyIntegral.nativeCoherentFamilyColumnSumTarget,
      `Poincare4D.ActualNativeCoherentFamilySigns.nativeCoherentFamilyDegreeTarget)]
  for (name,source,target) in forgets do
    let some ci := env.find? name | throwError "Missing full old-property forget {name}"
    let expected : Expr := .forallE .anonymous (mkConst source) (mkConst target) .default
    unless (←liftTermElabM <| Meta.isDefEq ci.type expected) do
      throwError "Changed complete old-property forget type {name}"
    liftIO <| IO.println s!"FORGET {name} {source} {target}"
  liftIO <| IO.println "SAME_COHERENT_UNITS_BEFORE_ANY_TARGET_ACTUAL_PRIMITIVE_FULL_CLASSVALUE_TRUE_INTEGER_FINSUPP_SUPPORT_COMBINATIONS_ENTIRE_LOCAL_GLOBAL_READ_BODY_PRESERVED"
  let required : Array Name := #[`Poincare4D.ActualNativeCoherentFamilyIntegral.nativeCoherentFamilyIntegralTarget_holds,`Poincare4D.ActualNativeCoherentFamilyIntegral.nativeCoherentFamilyColumnSumTarget_holds,`Poincare4D.ActualNativeCoherentFamilyIntegral.actual_native_coherent_family_integral,`Poincare4D.ActualNativeCoherentFamilySigns.actual_native_coherent_family_degree,`Poincare4D.ActualNativeTubeRoleReadCoefficient.tube_read_target_full_value,`Poincare4D.ActualNativeTubeRoleReadCoefficient.target_canonical_sphere_primitive,`Poincare4D.ActualNativeTubeRoleReadCoefficient.integral_homeomorph_map_bijective,`Poincare4D.ActualNativeTubeRoleReadCoefficient.targetCanonicalSphereClass,`Poincare4D.ActualSphereHomologyOutwardComparison.integralCanonicalSphereClass,`Poincare4D.ActualNativeTubeIntegralDegree.actual_native_tube_integral_degree,`Poincare4D.ActualNativeCoherentFamilySigns.nativeCoherentFamilyLocalTarget_holds,`Poincare4D.ActualNativeTubeUniformLocalThom.actual_native_local_homology_uniform_unit,`Poincare4D.ActualNativeTubeWholeOrientation.nativeTubeOutwardOrientationTarget_holds,`add_zsmul,`zero_zsmul,`Finset.sum_insert,`Finset.mul_sum]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["integralSingularHomologyMap_comp"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "GENERIC_COHERENT_INTEGRAL_ROWS_NOT_ORIGINAL_MATRIX_GEN_APPLICATION_ACTUAL_ZERO_WHITNEY_FRAME_DET_CASSON_CANCELLATION_ORIGINAL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
