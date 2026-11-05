import NativeTubeRoleReadZeroMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeTubeRoleReadZero

theorem checked_full_raw : nativeTubeRoleReadZeroTarget := actual_native_tube_role_read_zero

end Poincare4D.ActualNativeTubeRoleReadZero

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`NativeTubeRoleReadZeroTarget,
    `NativeTubeRoleReadZeroCore,
    `NativeTubeRoleReadZeroMain,
    `AuditNativeTubeRoleReadZero]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditNativeTubeRoleReadZero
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
  let producer := `Poincare4D.ActualNativeTubeRoleReadZero.actual_native_tube_role_read_zero
  let target := `Poincare4D.ActualNativeTubeRoleReadZero.nativeTubeRoleReadZeroTarget
  let literal := `Poincare4D.ActualNativeTubeRoleReadZero.actual_native_tube_role_read_zero_literal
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
  let required : Array Name := #[`Poincare4D.ActualNativeTubeRoleReadZero.nativeTubeRoleReadZeroTarget_holds,
    `Poincare4D.ActualNativeTubeRoleCoefficient.actual_native_tube_role_coefficient,
    `Poincare4D.ActualNativeTubeRoleCoefficient.actual_native_fixed_normal_orientation,
    `Poincare4D.ActualNativeTubeIntegralDegree.actual_native_tube_integral_degree,
    `Poincare4D.ActualNativeTubeIntegralDegree.native_tube_integral_degree_zero,
    `Poincare4D.ActualNativeTubeIntegralDegree.integral_homeomorph_map_zero_iff,
    `Poincare4D.ActualNativeTubeIntegralDegree.canonical_integral_sphere_degree_zero,
    `Poincare4D.ActualNativeTubeIntegralDegree.canonical_integral_sphere_degree_action,
    `Poincare4D.ActualNativeTubeIntegralDegree.integer_absolute_homology_naturality,
    `Poincare4D.ActualOriginalNormalTubeCollapse.normalDiskOnePointSphere,
    `Poincare4D.ActualNativeTubeIntegralDegree.tubeReadToTarget]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["reducedSingularHomologySuccIso_naturality",
    "euclideanSphereDegree_generator",
    "integral_canonical_sphere_primitive",
    "normalTubeCollapse"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_CANONICAL_NORMAL_DISK_SPHERE_HOMEOMORPH_ONE_ROLE_UNIT_BEFORE_ALL_NORMALS_PRESERVED_FULL_ROLE_EQUALITY_ANY_REAL_TARGET_HOMEOMORPH_REVERSED_ORDINARY_CANONICAL_H2_CLASS_ZERO_IFF_GENUINE_FORWARD_NATIVE_TUBE_DEGREE_ZERO"
  liftIO <| IO.println "NO_DESIRED_ZERO_POSITIVE_UNIT_OR_COMPATIBLE_FRAME_PREMISE_NO_ACTUAL_DEGREE_VANISHING_ORIGINAL_STAGE_ORIENTATION_APPLICATION_FULL_BASIS_SIGNED_LEDGER_WHITNEY_DET_CASSON_CANCELLATION_OR_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
