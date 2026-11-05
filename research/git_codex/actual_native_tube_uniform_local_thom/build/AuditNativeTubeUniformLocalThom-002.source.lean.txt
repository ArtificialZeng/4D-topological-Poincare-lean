import NativeTubeUniformLocalThomMain
import NativeThomPrimaryAbsence
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeTubeUniformLocalThom.Gate
theorem checked_raw : Poincare4D.ActualNativeTubeUniformLocalThom.fixedSphereChartGeneratorTarget := Poincare4D.ActualNativeTubeUniformLocalThom.actual_fixed_sphere_chart_generator
end Poincare4D.ActualNativeTubeUniformLocalThom.Gate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`FixedSphereChartGeneratorTarget,`NativeThomPrimaryAbsence,`NativeThomSphereMapHomotopy,`NativeThomBoundaryHomotopy,`NativeThomInjectiveDeterminantSign,`NativeThomInjectiveOrientationCharacter,`FixedSphereIdentity,`FixedSphereTransition,`FixedSphereCanonicalGenerator,`FixedSphereTransitionDegree,`FixedSphereChartGeneratorCore,`NativeTubeUniformLocalHomology,`NativeTubeUniformLocalThomCore,`NativeTubeUniformLocalThomMain,`AuditNativeTubeUniformLocalThom]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditNativeTubeUniformLocalThom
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
    if m != `NativeThomPrimaryAbsence && modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  let producers : Array Name := #[`Poincare4D.ActualNativeTubeUniformLocalThom.actual_fixed_sphere_chart_generator,`Poincare4D.ActualNativeTubeUniformLocalThom.actual_native_tube_uniform_local_thom]
  let targets : Array Name := #[`Poincare4D.ActualNativeTubeUniformLocalThom.fixedSphereChartGeneratorTarget,`Poincare4D.ActualNativeTubeRoleCoefficient.nativeTubeRoleThomTarget]
  let literals : Array Name := #[`Poincare4D.ActualNativeTubeUniformLocalThom.actual_fixed_sphere_chart_generator_literal,`Poincare4D.ActualNativeTubeUniformLocalThom.actual_native_tube_uniform_local_thom_literal]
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
        let provider := match env.getModuleIdxFor? n with
          | some i => env.header.moduleNames[i.toNat]!
          | none => `AuditNativeTubeUniformLocalThom
        unless provider.toString.startsWith "Init." || provider.toString.startsWith "Lean." do
          throwError "Mathematical implementedBy replacement {n}: {impl}"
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
  for n in #[`Poincare4D.ActualNativeTubeRoleCoefficient.actual_native_tube_role_coefficient,
      `Poincare4D.ActualNativeTubeRoleCoefficient.nativeTubeRoleCoefficient_of_fixedNormalOrientation,
      `Poincare4D.ActualNativeTubeRoleCoefficient.actual_native_local_homology_unit] do
    if seen.contains n then throwError "Pointwise uniform Thom proof improperly wraps global/fixed-b producer {n}"
  liftIO <| IO.println "EXACT_OLD_RAW_ALL_NORMAL_PARAMETERS_FULL_FINITE_SOURCE_FIBRES_SAME_PHYSICAL_POINT_UNIFORM_FIXED_E_LOCAL_GENERATOR_ONE_UNIT_BEFORE_ALL"
  let required : Array Name := #[`Poincare4D.ActualNativeTubeUniformLocalThom.fixedSphereChartGeneratorTarget_holds,`Poincare4D.ActualNativeTubeUniformLocalThom.identity_actual_local_index,`Poincare4D.ActualNativeTubeUniformLocalThom.actual_chart_generator_transition,`Poincare4D.ActualNativeTubeUniformLocalThom.canonical_chart_generator_locallyConstant,`Poincare4D.ActualNativeTubeUniformLocalThom.chart_transition_degree_locallyConstant,`Poincare4D.ActualNativeTubeUniformLocalThom.actual_finite_chart_uniform_generator,`Poincare4D.ActualNativeTubeUniformLocalThom.actual_native_local_homology_uniform_unit,`Poincare4D.ActualNativeTubeUniformLocalThom.nativeTubeRoleThomTarget_holds,`DifferentialGeometry.LocalDegree.isLocallyConstant_euclideanLocalDegree_sub_of_injOn,`DifferentialGeometry.LocalDegree.euclideanLocalDegree_sub_eq_of_mem_ball,`Poincare4D.ActualSphereChartLocalIndex.sphere_local_index_eq_chart_degree,`Poincare4D.ActualSphereFiniteLocalDegree.sphere_degree_eq_finsum_actual_local,`Poincare4D.ActualSphereHomologyOutwardComparison.sphereOutwardConventionTarget_holds,`Poincare4D.ActualOriginalFiniteSphereChart.sphere_chart_factor_restrOpen,`Poincare4D.ActualOriginalFiniteSphereChart.actualFiniteSphereChart_source,`Poincare4D.ActualOriginalFiniteSphereChart.originalFiniteTargetChart_canonical,`Poincare4D.ActualOriginalFiniteSphereChart.originalTransverseNormalTarget_holds,`Poincare4D.ActualNativeTubeRoleCoefficient.actual_native_reading_eq_fderiv,`Poincare4D.ActualNativeTubeRoleCoefficient.actual_source_matrix_det_eq,`Poincare4D.ActualNativeTubeWholeOrientation.nativeTubeOutwardOrientationTarget_holds,`Poincare4D.ActualNativeTubeWholeOrientation.actual_normal_ball_preconnected,`Poincare4D.ActualNativeTubeRoleCoefficient.actual_native_normal_role_ratio,`Poincare4D.ActualNativeTubeRoleCoefficient.actual_native_transverse_swap]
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
  liftIO <| IO.println "LOCAL_THOM_ONLY_NOT_FULL_MATRIX_BASIS_ACTUAL_ZERO_PRESCRIBED_WHITNEY_FRAME_DET_CASSON_CANCELLATION_ORIGINAL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
