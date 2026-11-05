import NativeTubeIntegralDegreeMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeTubeIntegralDegree
theorem checked_raw : Poincare4D.ActualNativeTubeIntegralDegree.nativeTubeIntegralDegreeTarget := Poincare4D.ActualNativeTubeIntegralDegree.actual_native_tube_integral_degree
end Poincare4D.ActualNativeTubeIntegralDegree

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`NativeTubeIntegralDegreeTarget,`CanonicalIntegralDegree,`NativeTubeIntegralDegreeCore,`NativeTubeIntegralDegreeMain,`AuditNativeTubeIntegralDegree]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditNativeTubeIntegralDegree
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
  let producers : Array Name := #[`Poincare4D.ActualNativeTubeIntegralDegree.actual_canonical_integral_sphere_degree,`Poincare4D.ActualNativeTubeIntegralDegree.actual_native_tube_integral_degree]
  let targets : Array Name := #[`Poincare4D.ActualNativeTubeIntegralDegree.canonicalIntegralSphereDegreeTarget,`Poincare4D.ActualNativeTubeIntegralDegree.nativeTubeIntegralDegreeTarget]
  let literals : Array Name := #[`Poincare4D.ActualNativeTubeIntegralDegree.actual_canonical_integral_sphere_degree_literal,`Poincare4D.ActualNativeTubeIntegralDegree.actual_native_tube_integral_degree_literal]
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
  let required : Array Name := #[`Poincare4D.ActualNativeTubeIntegralDegree.integer_absolute_homology_naturality,`Poincare4D.ActualNativeTubeIntegralDegree.integer_absolute_homology_naturality_apply,`Poincare4D.ActualNativeTubeIntegralDegree.canonical_integral_sphere_degree_action,`Poincare4D.ActualNativeTubeIntegralDegree.canonical_integral_sphere_degree_zero,`Poincare4D.ActualNativeTubeIntegralDegree.integral_homeomorph_map_zero_iff,`Poincare4D.ActualNativeTubeIntegralDegree.native_tube_integral_degree_action,`Poincare4D.ActualNativeTubeIntegralDegree.native_tube_integral_degree_zero,`Poincare4D.ActualNativeTubeIntegralDegree.tubeReadToTarget,`Poincare4D.ActualSphereHomologyOutwardComparison.integerAbsoluteIso,`Poincare4D.ActualSphereHomologyOutwardComparison.integerChainIso,`Poincare4D.ActualSphereHomologyOutwardComparison.integerCoefficientIso,`Poincare4D.ActualSphereHomologyOutwardComparison.integer_chain_naturality,`Poincare4D.ActualSphereHomologyOutwardComparison.integralCanonicalSphereClass,`Poincare4D.ActualSphereHomologyOutwardComparison.integral_canonical_sphere_primitive,`Poincare4D.ActualOriginalHomologicalIncidence.tubeIncidenceDegree,`Poincare4D.ActualOriginalNormalTubeCollapse.normalTubeCollapse,`Poincare4D.ActualOriginalNormalTubeCollapse.collapsedSheetMap,`Poincare4D.ActualOriginalNormalTubeCollapse.collapsedSphereMap]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["reducedSingularHomologySuccIso_naturality","euclideanSphereDegree_generator","integralSingularHomologyMap_comp","integralSingularHomologyMap_id","reducedSingularHomologySuccIso"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let some (.defnInfo cls) := env.find? `Poincare4D.ActualSphereHomologyOutwardComparison.integralCanonicalSphereClass | throwError "Missing real canonical class definition"
  for n in #[`Poincare4D.ActualSphereHomologyOutwardComparison.integerAbsoluteIso,
      `DifferentialGeometry.Homology.reducedSingularHomologySuccIso,
      `DifferentialGeometry.LocalDegree.euclideanSphereTopGenerator] do
    unless cls.value.getUsedConstants.contains n do throwError "Canonical class lost actual iso/generator ingredient {n}"
  let some (.defnInfo rd) := env.find? `Poincare4D.ActualNativeTubeIntegralDegree.tubeReadToTarget | throwError "Missing physical target read definition"
  unless rd.value.getUsedConstants.contains `Poincare4D.ActualOriginalNormalTubeCollapse.collapsedSheetMap do
    throwError "Target read not actual whole collapse after same source"
  for n in #[`DifferentialGeometry.LocalDegree.euclideanSphereDegree,
      `Poincare4D.ActualSphereHomologyOutwardComparison.integralCanonicalSphereClass] do
    if rd.value.getUsedConstants.contains n then throwError "Target read defined from desired class/degree output"
  liftIO <| IO.println "INTRINSIC_SAME_CANONICAL_REDUCED_GENERATOR_THROUGH_BOTH_ACTUAL_ISOS_AND_PHYSICAL_WHOLE_TUBE_READ_NOT_FROM_DEGREE_OUTPUT"
  liftIO <| IO.println "ACTUAL_ORDINARY_INTEGRAL_CANONICAL_CLASS_EQUALS_GENUINE_REDUCED_NATIVE_DEGREE_TIMES_SAME_CLASS_ANY_TRUE_TARGET_HOMEO_ZERO_IFF_DEGREE_ZERO_REAL_INVERSE_NO_ROLE_BASIS_FRAME_OR_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
