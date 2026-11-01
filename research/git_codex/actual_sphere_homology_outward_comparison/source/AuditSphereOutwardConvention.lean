import NativeCoefficientMain
import SphereOutwardClassMain
import SphereOutwardConventionMain
import OriginalBandOutwardCountMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSphereOutwardGate
theorem checked_raw : Poincare4D.ActualSphereHomologyOutwardComparison.nativeHomologyCoefficientTarget := Poincare4D.ActualSphereHomologyOutwardComparison.actual_homology_coefficient_comparison
end Poincare4D.ActualSphereOutwardGate

namespace Poincare4D.ActualSphereOutwardGate
theorem checked_full_old_contract : Poincare4D.ActualOriginalSphereIdentification.originalBandFiniteChartTarget :=
  Poincare4D.ActualOriginalSphereIdentification.originalBandOutwardCount_forget
    Poincare4D.ActualOriginalSphereIdentification.actual_original_band_outward_count
end Poincare4D.ActualSphereOutwardGate
open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`NativeCoefficientCharts,`NativeCoefficientCore,`NativeCoefficientMain,`NativeHomologyCoefficientTarget,`OriginalBandOutwardCountCore,`OriginalBandOutwardCountMain,`OriginalBandOutwardCountTarget,`PinnedSphereOutwardOrientation,`SphereCanonicalTransport,`SphereOutwardClassCore,`SphereOutwardClassMain,`SphereOutwardClassTarget,`SphereOutwardConventionCore,`SphereOutwardConventionMain,`SphereOutwardConventionTarget,`SphereOutwardNormalIndex,`AuditSphereOutwardConvention]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSphereOutwardConvention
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
  let producers : Array Name := #[`Poincare4D.ActualSphereHomologyOutwardComparison.actual_homology_coefficient_comparison,`Poincare4D.ActualSphereHomologyOutwardComparison.actual_sphere_outward_class,`Poincare4D.ActualSphereHomologyOutwardComparison.actual_sphere_homology_outward_convention,`Poincare4D.ActualOriginalSphereIdentification.actual_original_band_outward_count]
  let targets : Array Name := #[`Poincare4D.ActualSphereHomologyOutwardComparison.nativeHomologyCoefficientTarget,`Poincare4D.ActualSphereHomologyOutwardComparison.sphereOutwardClassTarget,`Poincare4D.ActualSphereHomologyOutwardComparison.sphereOutwardConventionTarget,`Poincare4D.ActualOriginalSphereIdentification.originalBandOutwardCountTarget]
  let literals : Array Name := #[`Poincare4D.ActualSphereHomologyOutwardComparison.actual_homology_coefficient_comparison_literal,`Poincare4D.ActualSphereHomologyOutwardComparison.actual_sphere_outward_class_literal,`Poincare4D.ActualSphereHomologyOutwardComparison.actual_sphere_homology_outward_convention_literal,`Poincare4D.ActualOriginalSphereIdentification.actual_original_band_outward_count_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals ++ #[`Poincare4D.ActualSphereOutwardGate.checked_full_old_contract]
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
  let defs : Array (Name × Array Name) := #[
    (`Poincare4D.ActualSphereHomologyOutwardComparison.integerRelativeIso,
      #[`DifferentialGeometry.Homology.relativeHomologyCoefficientIso]),
    (`Poincare4D.ActualSphereHomologyOutwardComparison.integerRelativeChainIso,
      #[`DifferentialGeometry.Homology.relativeChainComplexCoefficientIso]),
    (`Poincare4D.ActualSphereHomologyOutwardComparison.integralCanonicalSphereClass,
      #[`DifferentialGeometry.LocalDegree.euclideanSphereTopGenerator,
        `DifferentialGeometry.Homology.reducedSingularHomologySuccIso,
        `Poincare4D.ActualSphereHomologyOutwardComparison.integerAbsoluteIso]),
    (`Poincare4D.ActualSphereHomologyOutwardComparison.integralOriginGenerator,
      #[`DifferentialGeometry.Homology.euclideanLocalGenerator,
        `Poincare4D.ActualSphereHomologyOutwardComparison.integerRelativeIso]),
    (`Poincare4D.ActualSphereHomologyOutwardComparison.actualSphereOutwardOrientation,
      #[`DifferentialGeometry.Topology.sphereOutwardOrientation]),
    (`Poincare4D.ActualSphereHomologyOutwardComparison.outwardNormalIndex,
      #[`Poincare4D.ActualSphereHomologyOutwardComparison.outwardChartSign,
        `Poincare4D.ActualTransverseSphereCornerChart.ambientNormal,`fderiv,`LinearMap.det])]
  for (n,expected) in defs do
    let some (.defnInfo ci) := env.find? n | throwError "Missing actual orientation/chain definition {n}"
    let mut used : Std.HashSet Name := {}
    let mut aux := ci.value.getUsedConstants
    while !aux.isEmpty do
      let k := aux.back!
      aux := aux.pop
      unless used.contains k do
        used := used.insert k
        if k.toString.startsWith (n.toString ++ ".") then
          if let some ki := env.find? k then
            let vals : Array Expr := match ki with
              | .thmInfo v => #[v.value]
              | .defnInfo v => #[v.value]
              | .opaqueInfo v => #[v.value]
              | _ => #[]
            for v in vals do aux := aux ++ v.getUsedConstants
    for k in expected do
      unless used.contains k do throwError "Missing real chain/orientation ingredient {n}: {k}"
    for k in used.toArray do
      if k.toString.endsWith ".actualTubeSourceIndex" || k.toString.endsWith ".actualSphereLocalIndex" ||
          k.toString.endsWith ".tubeIncidenceDegree" || k.toString.endsWith ".sphereOutwardConventionTarget" then
        throwError "Assigned desired homological count/convention in independent definition {n}: {k}"
  liftIO <| IO.println "INTRINSIC_REAL_CHAIN_COEFFICIENTS_VOLUME_OUTWARD_ORIENTATION_AND_NORMAL_DERIVATIVE_NOT_ASSIGNED_COUNT"
  let required : Array Name := #[`Poincare4D.ActualSphereHomologyOutwardComparison.integerCoefficientIso,`Poincare4D.ActualSphereHomologyOutwardComparison.integerChainIso,`Poincare4D.ActualSphereHomologyOutwardComparison.integerAbsoluteIso,`Poincare4D.ActualSphereHomologyOutwardComparison.integerRelativeIso,`Poincare4D.ActualSphereHomologyOutwardComparison.integerRelativeChainIso,`Poincare4D.ActualSphereHomologyOutwardComparison.integer_chain_naturality,`Poincare4D.ActualSphereHomologyOutwardComparison.integer_projection_chain,`Poincare4D.ActualSphereHomologyOutwardComparison.integer_relative_chain_naturality,`Poincare4D.ActualSphereHomologyOutwardComparison.integer_projection_homology,`Poincare4D.ActualSphereHomologyOutwardComparison.integer_relative_homology_naturality,`Poincare4D.ActualSphereHomologyOutwardComparison.integer_chart_homology_naturality,`Poincare4D.ActualSphereHomologyOutwardComparison.integer_iso_square_inverse,`Poincare4D.ActualSphereHomologyOutwardComparison.nativeHomologyCoefficientTarget_holds,`Poincare4D.ActualSphereHomologyOutwardComparison.integralOriginGenerator,`Poincare4D.ActualSphereHomologyOutwardComparison.actualSphereOutwardOrientation,`Poincare4D.ActualSphereHomologyOutwardComparison.outwardChartSign,`Poincare4D.ActualSphereHomologyOutwardComparison.integralCenteredChart,`Poincare4D.ActualSphereHomologyOutwardComparison.integral_origin_generator_primitive,`Poincare4D.ActualSphereHomologyOutwardComparison.actual_sphere_outward_locality,`Poincare4D.ActualSphereHomologyOutwardComparison.sphereOutwardClassTarget_holds,`Poincare4D.ActualSphereHomologyOutwardComparison.integralCanonicalSphereClass,`Poincare4D.ActualSphereHomologyOutwardComparison.integral_canonical_sphere_primitive,`Poincare4D.ActualSphereHomologyOutwardComparison.integral_centered_canonical_class,`Poincare4D.ActualSphereHomologyOutwardComparison.sphereOutwardConventionTarget_holds,`Poincare4D.ActualSphereHomologyOutwardComparison.outwardNormalIndex,`Poincare4D.ActualOriginalSphereIdentification.originalBandOutwardCountTarget_holds,`Poincare4D.ActualOriginalSphereIdentification.originalBandOutwardCount_forget,`Poincare4D.ActualOriginalSphereIdentification.originalBandFiniteChartTarget_holds]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["exists_unique_absolute_generator_of_tangent_orientation_locality","sphereOutwardOrientation_chart_isLocallyConstant","sphere_outward_volumeForm_ne_zero","relativeHomologyCoefficientIso","relativeChainComplexCoefficientIso","sphereChartFactor_generator","euclideanLocalGeneratorAt_translate","euclideanSphereTopReducedHomologyEquiv_generator"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_ONE_GLOBAL_CANONICAL_HOMOLOGY_OUTWARD_UNIT_BEFORE_ALL_POINTS_CHARTS_FULL_ORIGINAL_BAND_OUTWARD_NORMAL_LOCAL_AND_GLOBAL_COUNT_NOT_HANDLE_ZERO_OR_UNIT_OR_PRESCRIBED_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 4 LITERALS 4 STD3 {allowed}"
