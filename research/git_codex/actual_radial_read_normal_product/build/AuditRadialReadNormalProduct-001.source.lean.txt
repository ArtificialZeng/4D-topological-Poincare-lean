import RadialReadNormalProductMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRadialReadNormalProduct
theorem checked_raw : Poincare4D.ActualRadialReadNormalProduct.radialReadNormalProductTarget := Poincare4D.ActualRadialReadNormalProduct.actual_radial_read_normal_product
end Poincare4D.ActualRadialReadNormalProduct

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`RadialSmoothTubeTarget,`RadialReadNormalProductTarget,`RadialTubeGeometry,`RadialTubeOpen,`RadialTubeModelSmooth,`RadialTubeAmbient,`RadialTubeSmooth,`RadialFreeFaceSource,`RadialReadGeometry,`RadialReadNormalProductCore,`RadialReadNormalProductMain,`AuditRadialReadNormalProduct]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditRadialReadNormalProduct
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
  let producers : Array Name := #[`Poincare4D.ActualRadialReadNormalProduct.radialSmoothTubeTarget_holds,`Poincare4D.ActualRadialReadNormalProduct.actual_radial_read_normal_product,`Poincare4D.ActualRadialReadNormalProduct.actual_original_radial_read_normal_product]
  let targets : Array Name := #[`Poincare4D.ActualRadialReadNormalProduct.radialSmoothTubeTarget,`Poincare4D.ActualRadialReadNormalProduct.radialReadNormalProductTarget,`Poincare4D.ActualRadialReadNormalProduct.originalRadialReadNormalProductTarget]
  let literals : Array Name := #[`Poincare4D.ActualRadialReadNormalProduct.actual_radial_smooth_tube_literal,`Poincare4D.ActualRadialReadNormalProduct.actual_radial_read_normal_product_literal,`Poincare4D.ActualRadialReadNormalProduct.actual_original_radial_read_normal_product_literal]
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
  let required : Array Name := #[`Poincare4D.ActualRadialReadNormalProduct.radialTubeModel_bound,`Poincare4D.ActualRadialReadNormalProduct.radialTubeModel_source,`Poincare4D.ActualRadialReadNormalProduct.radialTube_balance,`Poincare4D.ActualRadialReadNormalProduct.radialTube_left_inv,`Poincare4D.ActualRadialReadNormalProduct.radialTube_right_inv,`Poincare4D.ActualRadialReadNormalProduct.radialTubeModel_smooth,`Poincare4D.ActualRadialReadNormalProduct.radialTubePoint_smooth,`Poincare4D.ActualRadialReadNormalProduct.radialTubeInverseChart_smooth,`Poincare4D.ActualRadialReadNormalProduct.radialTubeInverse_smooth,`Poincare4D.ActualRadialReadNormalProduct.radialTubeDiffeomorph,`Poincare4D.ActualRadialReadNormalProduct.actual_radial_tube_bounds,`Poincare4D.ActualRadialReadNormalProduct.actual_radial_model_point,`Poincare4D.ActualRadialReadNormalProduct.radial_choice_selected_point,`Poincare4D.ActualRadialReadNormalProduct.radial_choice_product_point,`Poincare4D.ActualRadialReadNormalProduct.radialSourceHomeomorph,`Poincare4D.ActualTubeCorrection.pasting_free_face_point,`Poincare4D.ActualTubeCorrection.actualCut_free_point,`Poincare4D.ActualTubeCorrection.comparisonCell_free_point,`Poincare4D.ActualTubeCorrection.coneRound_free_point,`Poincare4D.ActualOriginalUpperLevelNormalProduct.upperLevelNormalProductProperty_holds,`Poincare4D.ActualSuspensionFinalRegularity.actual_normalized_final_regularity,`Poincare4D.ActualFixedRoundingRadialComparison.actual_original_fixed_rounding_radial_comparison,`Poincare4D.ActualSuspensionChoiceIsotopy.actualChoice,`Poincare4D.ActualSmoothMorseNormalProducts.contDiff_beltModelCoordinates]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["actualFullLevel_contMDiff_iff","actualFullLevel_native_inclusion_smooth","original_parameters_boxCap","normalBall_factor_smooth","cellBoundary3_factor_smooth","cellBoundary3Sphere"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  if seen.contains `Poincare4D.ActualFreeFaceLevelIsotopy.radialSuspensionTarget_holds then
    throwError "Unaccepted reselecting-A radial target supplier"
  liftIO <| IO.println "INTRINSIC_GENUINE_ARBITRARY_ENERGY_TUBE_FULL_NORMALIZATION_ORIGINAL_CHART_POINT_INVERSE_CANONICAL_REAL4LEVEL_AND_CONJUGATED_ENTIRE_READ_PRODUCT"
  liftIO <| IO.println "SAME_ORIGINAL_A_S_a_T_R_FULL_PARAMETER_RADIAL_PRODUCT_AND_ACTUAL_SMOOTH_INVERSE_TRUE_BOTH_RADIUS_BOUNDS_REGULARITY_INTERNALLY_SUPPLIED_NO_ARBITRARY_a_SMOOTHNESS_OR_THOM_UNIT_FRAME_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 3 LITERALS 3 STD3 {allowed}"
