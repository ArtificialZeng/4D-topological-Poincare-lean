import NativeTubeRoleCoefficientMain
import NativeProductOrientationPreflight
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeTubeRoleCoefficient

theorem checked_global_raw : nativeTubeRoleCoefficientTarget := actual_native_tube_role_coefficient
theorem checked_root_global_raw : Poincare4D.ActualNativeTubeRoleSymmetry.nativeTubeRoleSymmetryTarget :=
  actual_native_tube_role_symmetry
theorem checked_fixed_normal_raw : nativeTubeFixedNormalOrientationTarget :=
  actual_native_tube_fixed_normal_orientation

end Poincare4D.ActualNativeTubeRoleCoefficient

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`NativeProductOrientationPreflight,
    `NativeProductOrientationReuse,
    `NativeTubeFixedNormalTarget,
    `NativeTubeOrientationTarget,
    `NativeTubeRoleCanonicalCoordinates,
    `NativeTubeRoleCoefficientCore,
    `NativeTubeRoleCoefficientMain,
    `NativeTubeRoleCoefficientTarget,
    `NativeTubeRoleFiniteReduction,
    `NativeTubeRoleFixedNormalCore,
    `NativeTubeRoleGlobalOfFixedNormal,
    `NativeTubeRoleLocalHomology,
    `NativeTubeRoleMetricGeometry,
    `NativeTubeRoleNormalDictionary,
    `NativeTubeRoleNormalSigns,
    `NativeTubeRoleOrientationAlgebra,
    `NativeTubeRoleOrientationDictionary,
    `NativeTubeRoleOrientationTests,
    `NativeTubeRoleOrientationTransport,
    `NativeTubeRoleProductBasis,
    `NativeTubeRoleProductChartBasis,
    `NativeTubeRoleProductModelBasis,
    `NativeTubeRoleProductNativeValue,
    `NativeTubeRoleProductOrientation,
    `NativeTubeRoleProductReading,
    `NativeTubeRoleProductSign,
    `NativeTubeRolePulledReading,
    `NativeTubeRoleSourceConnectedness,
    `NativeTubeRoleSphereOrientation,
    `NativeTubeRoleTangentRead,
    `NativeTubeRoleThomTarget,
    `NativeTubeRoleTransversality,
    `AuditNativeTubeRoleCoefficient]
  let declaredOnly : Array Name := #[
    `Poincare4D.ActualNativeTubeRoleCoefficient.nativeTubeRoleThomTarget,
    `Poincare4D.ActualNativeTubeRoleCoefficient.nativeTubeOutwardOrientationTarget]
  for target in declaredOnly do
    let some (.defnInfo _) := env.find? target | throwError "Missing honest stronger frontier {target}"
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditNativeTubeRoleCoefficient
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard owned axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      if let .thmInfo _ := ci then
        for target in declaredOnly do
          if (←liftTermElabM <| Meta.isDefEq ci.type (mkConst target)) then
            throwError "Stronger whole-normal or Thom raw not supplied by this gate: {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if m == `NativeProductOrientationPreflight then
      unless env.header.moduleNames.contains m do throwError "Missing actual no-declaration preflight module"
    else if modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  let producers : Array Name := #[
    `Poincare4D.ActualNativeTubeRoleCoefficient.actual_native_tube_role_coefficient,
    `Poincare4D.ActualNativeTubeRoleCoefficient.actual_native_tube_fixed_normal_orientation]
  let targets : Array Name := #[
    `Poincare4D.ActualNativeTubeRoleCoefficient.nativeTubeRoleCoefficientTarget,
    `Poincare4D.ActualNativeTubeRoleCoefficient.nativeTubeFixedNormalOrientationTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualNativeTubeRoleCoefficient.actual_native_tube_role_coefficient_literal,
    `Poincare4D.ActualNativeTubeRoleCoefficient.actual_native_tube_fixed_normal_orientation_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing complete literal"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed complete literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let some (.defnInfo ownRaw) := env.find? targets[0]! | throwError "Missing own global raw"
  let some (.defnInfo rootRaw) := env.find? `Poincare4D.ActualNativeTubeRoleSymmetry.nativeTubeRoleSymmetryTarget |
    throwError "Missing Root global raw"
  unless (←liftTermElabM <| Meta.isDefEq ownRaw.value rootRaw.value) do
    throwError "Changed full original Root global raw"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals ++ #[`Poincare4D.ActualNativeTubeRoleCoefficient.actual_native_tube_role_symmetry]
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
  let required : Array Name := #[`Poincare4D.ActualNativeTubeRoleCoefficient.nativeTubeRoleCoefficientTarget_holds,
    `Poincare4D.ActualNativeTubeRoleCoefficient.nativeTubeRoleCoefficient_of_fixedNormalOrientation,
    `Poincare4D.ActualNativeTubeRoleCoefficient.actual_native_fixed_normal_orientation,
    `Poincare4D.ActualNativeTubeRoleCoefficient.actual_native_correction_orientation_dictionary,
    `Poincare4D.ActualNativeTubeRoleCoefficient.actual_product_native_reference_test,
    `Poincare4D.ActualNativeTubeRoleCoefficient.actual_wholeTube_pulled_native_test,
    `Poincare4D.ActualNativeTubeRoleCoefficient.actual_product_orientation_agreement_locallyConstant,
    `Poincare4D.ActualNativeTubeRoleCoefficient.actual_source_sphere_preconnected,
    `Poincare4D.ActualNativeTubeRoleCoefficient.exists_actual_finite_transverse_pair,
    `Poincare4D.ActualNativeTubeRoleCoefficient.actual_native_local_homology_unit,
    `Poincare4D.ActualNativeTubeRoleCoefficient.actual_native_normal_role_ratio,
    `Poincare4D.ActualNativeTubeRoleCoefficient.actual_native_transverse_swap,
    `Poincare4D.ActualNativeTubeRoleCoefficient.actual_normalBallValueDerivative_eq_refl,
    `Poincare4D.ActualNativeTubeRoleCoefficient.actual_cellSphere_mfderiv_eq_id,
    `DifferentialGeometry.productOrientation,
    `DifferentialGeometry.productOrientation_characterization,
    `Poincare4D.ActualNativeTubeRoleSymmetry.actual_native_hit_exchange]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["native_orientation_comparison",
    "sphereOutwardOrientation_chart_isLocallyConstant","smoothOrientation_agreement_locallyConstant",
    "originalTubeFiniteLocalDegreeTarget_holds","sphereOutwardConventionTarget_holds",
    "tube_incidence_parallel","localSign_swap"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_ORIENTED_FOUR_LEVEL_BOTH_COMPLETE_NATIVE_SPHERE_TUBES_ONE_UNIT_BEFORE_ALL_NORMALS_GENUINE_SMOOTH_PRODUCT_PULLBACK_ORIENTATION_DICTIONARY_FIXED_NORMAL_SOURCE_SPHERE_CONSTANCY_FULL_HIT_EXCHANGE_LOCAL_HOMOLOGY_FINITE_DEGREE_NORMAL_PARALLEL"
  liftIO <| IO.println "STRONGER_WHOLE_NORMAL_AND_THOM_RAWS_DECLARED_ONLY_NOT_SUPPLIED_NO_ORIGINAL_STAGE_ORIENTATION_APPLICATION_FULL_C2_BASIS_INTEGER_MATRIX_WHITNEY_DET_CASSON_OR_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
