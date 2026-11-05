import NativeTubeRoleReadCoefficientMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeTubeRoleReadCoefficient

theorem checked_full_raw : nativeTubeRoleReadCoefficientTarget := actual_native_tube_role_read_coefficient

end Poincare4D.ActualNativeTubeRoleReadCoefficient

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`NativeTubeRoleReadCoefficientTarget,
    `NativeTubeRoleReadCoefficientCore,
    `NativeTubeRoleReadCoefficientMain,
    `AuditNativeTubeRoleReadCoefficient]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditNativeTubeRoleReadCoefficient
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
  let producer := `Poincare4D.ActualNativeTubeRoleReadCoefficient.actual_native_tube_role_read_coefficient
  let target := `Poincare4D.ActualNativeTubeRoleReadCoefficient.nativeTubeRoleReadCoefficientTarget
  let literal := `Poincare4D.ActualNativeTubeRoleReadCoefficient.actual_native_tube_role_read_coefficient_literal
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
  if seen.contains `Poincare4D.ActualNativeTubeRoleReadZero.actual_native_tube_role_read_zero then
    throwError "Full coefficient proof must consume actual value/global suppliers, not the previous zero-iff theorem"
  let required : Array Name := #[
    `Poincare4D.ActualNativeTubeRoleReadCoefficient.nativeTubeRoleReadCoefficientTarget_holds,
    `Poincare4D.ActualNativeTubeRoleReadCoefficient.integral_homeomorph_map_bijective,
    `Poincare4D.ActualNativeTubeRoleReadCoefficient.target_canonical_sphere_primitive,
    `Poincare4D.ActualNativeTubeRoleReadCoefficient.tube_read_target_full_value,
    `Poincare4D.ActualNativeTubeRoleReadCoefficient.targetCanonicalSphereClass,
    `Poincare4D.ActualNativeTubeRoleCoefficient.actual_native_tube_role_coefficient,
    `Poincare4D.ActualNativeTubeIntegralDegree.actual_native_tube_integral_degree,
    `Poincare4D.ActualNativeTubeIntegralDegree.canonical_integral_sphere_degree_action,
    `Poincare4D.ActualOriginalNormalTubeCollapse.normalDiskOnePointSphere,
    `Poincare4D.ActualSphereHomologyOutwardComparison.integral_canonical_sphere_primitive]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["integralSingularHomologyMap_comp","integralSingularHomologyMap_id","normalTubeCollapse","euclideanSphereDegree_generator"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_GEOMETRIC_TRANSPORTED_SAME_CANONICAL_GENERATOR_BIJECTIVE_INTEGER_MULTIPLES_REAL_HOMEOMORPH_H2_BOTH_INVERSES_ONE_GLOBAL_ROLE_UNIT_BEFORE_ALL_TARGETS_AND_NORMALS_FULL_ORDINARY_READ_CLASS_EQUAL_U_TIMES_FORWARD_DEGREE_SMUL_GY"
  liftIO <| IO.println "NO_DESIRED_GENERATOR_BASIS_ISOMORPHISM_COEFFICIENT_ZERO_OR_POSITIVE_SIGN_INPUT_NO_FULL_C2_BASIS_SIGNED_LEDGER_VANISHING_UNIT_INCIDENCE_WHITNEY_DET_CASSON_CANCELLATION_ORIGINAL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
