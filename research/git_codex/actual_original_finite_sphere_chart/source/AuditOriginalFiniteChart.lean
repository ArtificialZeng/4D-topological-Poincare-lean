import SphereOriginalChartMain
import OriginalFiniteTargetChartMain
import OriginalTransverseNormalMain
import OriginalBandFiniteChartMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteChartGate
theorem checked_raw : Poincare4D.ActualOriginalFiniteSphereChart.originalSphereChartTarget := Poincare4D.ActualOriginalFiniteSphereChart.actual_original_sphere_chart
end Poincare4D.ActualOriginalFiniteChartGate

namespace Poincare4D.ActualOriginalFiniteChartGate
theorem checked_full_old_contract : Poincare4D.ActualOriginalSphereIdentification.originalSphereFiniteCountTarget :=
  Poincare4D.ActualOriginalSphereIdentification.originalBandFiniteChart_forget Poincare4D.ActualOriginalSphereIdentification.actual_original_band_finite_chart
end Poincare4D.ActualOriginalFiniteChartGate
open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`OriginalBandFiniteChartCore,`OriginalBandFiniteChartMain,`OriginalBandFiniteChartTarget,`OriginalFiniteCollapseCoordinates,`OriginalFiniteSphereChart,`OriginalFiniteTargetChartCore,`OriginalFiniteTargetChartMain,`OriginalFiniteTargetChartTarget,`OriginalNormalTransverseLinear,`OriginalNormalTransverseRegular,`OriginalTransverseNormalMain,`OriginalTransverseNormalTarget,`SphereChartRestriction,`SphereOriginalChartCore,`SphereOriginalChartMain,`SphereOriginalChartTarget,`AuditOriginalFiniteChart]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalFiniteChart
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
  let producers : Array Name := #[`Poincare4D.ActualOriginalFiniteSphereChart.actual_original_sphere_chart,`Poincare4D.ActualOriginalFiniteSphereChart.actual_original_finite_target_chart,`Poincare4D.ActualOriginalFiniteSphereChart.actual_original_transverse_normal_regularity,`Poincare4D.ActualOriginalSphereIdentification.actual_original_band_finite_chart]
  let targets : Array Name := #[`Poincare4D.ActualOriginalFiniteSphereChart.originalSphereChartTarget,`Poincare4D.ActualOriginalFiniteSphereChart.originalFiniteTargetChartTarget,`Poincare4D.ActualOriginalFiniteSphereChart.originalTransverseNormalTarget,`Poincare4D.ActualOriginalSphereIdentification.originalBandFiniteChartTarget]
  let literals : Array Name := #[`Poincare4D.ActualOriginalFiniteSphereChart.actual_original_sphere_chart_literal,`Poincare4D.ActualOriginalFiniteSphereChart.actual_original_finite_target_chart_literal,`Poincare4D.ActualOriginalFiniteSphereChart.actual_original_transverse_normal_regularity_literal,`Poincare4D.ActualOriginalSphereIdentification.actual_original_band_finite_chart_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals ++ #[`Poincare4D.ActualOriginalFiniteChartGate.checked_full_old_contract]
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
    (`Poincare4D.ActualOriginalFiniteSphereChart.finiteSphereInclusionChart,
      #[`Topology.IsOpenEmbedding.toOpenPartialHomeomorph,`OnePoint.isOpenEmbedding_coe]),
    (`Poincare4D.ActualOriginalFiniteSphereChart.normalBallValueChart,
      #[`Topology.IsOpenEmbedding.toOpenPartialHomeomorph,`Poincare4D.ActualSmoothMorseNormalProducts.normalBallOpen]),
    (`Poincare4D.ActualOriginalFiniteSphereChart.actualFiniteSphereChart,
      #[`Poincare4D.ActualOriginalFiniteSphereChart.finiteSphereInclusionChart,
        `Poincare4D.ActualOriginalFiniteSphereChart.normalBallValueChart])]
  for (n,expected) in defs do
    let some (.defnInfo ci) := env.find? n | throwError "Missing actual finite chart definition {n}"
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
      unless used.contains k do throwError "Missing genuine finite chart ingredient {n}: {k}"
    for k in used.toArray do
      if k.toString.endsWith ".euclideanSphereDegree" || k.toString.endsWith ".actualSphereLocalIndex" ||
          k.toString.endsWith ".orientedEndpointCoefficient" || k.toString.endsWith ".nativeSign" then
        throwError "Assigned desired sign/index in chart construction {n}: {k}"
  liftIO <| IO.println "INTRINSIC_ACTUAL_FINITE_CHART_SAME_E_NOT_ASSIGNED_SIGN_FULL_OLD_CONTRACT"
  let required : Array Name := #[`Poincare4D.ActualOriginalFiniteSphereChart.originalSphereChartTarget_holds,`Poincare4D.ActualOriginalFiniteSphereChart.sphere_chart_homology_restrOpen,`Poincare4D.ActualOriginalFiniteSphereChart.sphere_chart_factor_restrOpen,`Poincare4D.ActualOriginalFiniteSphereChart.original_relative_map_congr,`Poincare4D.ActualOriginalFiniteSphereChart.finiteSphereInclusionChart,`Poincare4D.ActualOriginalFiniteSphereChart.normalBallValueChart,`Poincare4D.ActualOriginalFiniteSphereChart.actualFiniteSphereChart,`Poincare4D.ActualOriginalFiniteSphereChart.actualFiniteSphereChart_source,`Poincare4D.ActualOriginalFiniteSphereChart.actualFiniteSphereChart_target,`Poincare4D.ActualOriginalFiniteSphereChart.actualFiniteSphereChart_value,`Poincare4D.ActualOriginalFiniteSphereChart.finite_chart_collapse_on_tube,`Poincare4D.ActualOriginalFiniteSphereChart.finite_chart_collapse_germ,`Poincare4D.ActualOriginalFiniteSphereChart.finite_chart_collapse_actual_jet,`Poincare4D.ActualOriginalFiniteSphereChart.originalFiniteTargetChart_canonical,`Poincare4D.ActualOriginalFiniteSphereChart.originalFiniteTargetChartTarget_holds,`Poincare4D.ActualOriginalFiniteSphereChart.original_slice_derivative_injective,`Poincare4D.ActualOriginalFiniteSphereChart.original_transverse_normal_derivative_invertible,`Poincare4D.ActualOriginalFiniteSphereChart.originalTransverseNormalTarget_holds,`Poincare4D.ActualOriginalSphereIdentification.originalBandFiniteChartTarget_holds,`Poincare4D.ActualOriginalSphereIdentification.original_source_sphere_eq,`Poincare4D.ActualOriginalSphereIdentification.originalSphereFiniteCountTarget_holds,`Poincare4D.ActualOriginalSphereIdentification.originalBandFiniteChart_forget,`Poincare4D.ActualSphereChartLocalIndex.sphereChartLocalIndexTarget_holds,`Poincare4D.ActualSphereChartLocalIndex.sphereChartFactor,`Poincare4D.ActualSphereChartLocalIndex.sphereChartFactor_unit,`Poincare4D.ActualSphereFiniteLocalDegree.actualTubeSourceIndex,`Poincare4D.ActualSphereFiniteLocalDegree.actualSphereLocalIndex,`Poincare4D.ActualSphereFiniteLocalDegree.tubeSphereFibreEquiv]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["normalTubeCollapse_apply","ambientNormal_smoothAt","paired_normal_linear_injective","ambientNormal_ker_eq_slice_range","equalSet_map_represented_derivative","represented_derivative_eq_written","puncturedNeighborhoodHomologyIso_hom","chartLocalHomologyIso_inclusion","relativeHomologyMap_comp","isolatedZero_congr","euclideanLocalDegree_congr","euclideanLocalDegree_eq_sign_det_fderiv"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "SAME_E_ALL_FINITE_CHART_TRUE_AMBIENT_NORMAL_JET_ORIGINAL_TRANSVERSE_REGULARITY_AND_FULL_RETAINED_ORIGINAL_BAND_LOCAL_INDEX_NOT_OUTWARD_IDENTIFICATION_NORMALIZED_ZERO_OR_UNIT_OR_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 4 LITERALS 4 STD3 {allowed}"
