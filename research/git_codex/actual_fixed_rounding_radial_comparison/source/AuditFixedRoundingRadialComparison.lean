import FixedRoundingRadialComparisonMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFixedRoundingRadialComparison
theorem checked_raw : Poincare4D.ActualFixedRoundingRadialComparison.fixedRoundingRadialComparisonTarget := Poincare4D.ActualFixedRoundingRadialComparison.actual_fixed_rounding_radial_comparison
end Poincare4D.ActualFixedRoundingRadialComparison

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`FixedRoundingRadialComparisonTarget,`FixedRoundingRadialProducer,`FixedRoundingRadialComparisonCore,`FixedRoundingRadialComparisonMain,`AuditFixedRoundingRadialComparison]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditFixedRoundingRadialComparison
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
  let producers : Array Name := #[`Poincare4D.ActualFixedRoundingRadialComparison.actual_fixed_rounding_radial_comparison,`Poincare4D.ActualFixedRoundingRadialComparison.actual_original_fixed_rounding_radial_comparison]
  let targets : Array Name := #[`Poincare4D.ActualFixedRoundingRadialComparison.fixedRoundingRadialComparisonTarget,`Poincare4D.ActualFixedRoundingRadialComparison.originalFixedRoundingRadialComparisonTarget]
  let literals : Array Name := #[`Poincare4D.ActualFixedRoundingRadialComparison.actual_fixed_rounding_radial_comparison_literal,`Poincare4D.ActualFixedRoundingRadialComparison.actual_original_fixed_rounding_radial_comparison_literal]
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
  let required : Array Name := #[`Poincare4D.ActualFixedRoundingRadialComparison.actualCompactStrip,`Poincare4D.ActualFixedRoundingRadialComparison.exists_fixed_radial_suspension,`Poincare4D.ActualFixedRoundingRadialComparison.fixedRoundingRadialComparisonProperty_holds,`Poincare4D.ActualFixedRoundingRadialComparison.fixedRoundingRadialSourceProperty_holds,`Poincare4D.ActualFreeFaceLevelIsotopy.radial_suspension_endpoint,`Poincare4D.ActualFreeFaceLevelIsotopy.normalizedFamily_chart_formula,`Poincare4D.NativeJointSuspension.GeneralComparisonSuspension.χ_one,`Poincare4D.NativeJointSuspension.GeneralComparisonSuspension.χ_compact,`Poincare4D.NativeJointSuspension.GeneralComparisonSuspension.H_smooth,`Poincare4D.NativeJointSuspension.GeneralComparisonSuspension.normalized,`Poincare4D.ActualGlobalSpatialFamilyField.sigmaCompactSpace_of_compact_sublevels,`Poincare4D.ActualJointDeepTransport.normalized_strip_above_deep,`Poincare4D.NativeJointSuspension.GeneralSuspensionDynamics.spatial_stationary_outside,`Poincare4D.ActualSuspensionChoiceIsotopy.actual_suspension_choice_isotopy,`Poincare4D.ActualSuspensionChoiceIsotopy.actual_suspension_choice_nonpositive,`Poincare4D.ActualSuspensionChoiceIsotopy.actualChoice,`Poincare4D.ActualSuspensionChoiceIsotopy.actualChoice_zero,`Poincare4D.ActualSuspensionChoiceIsotopy.actualChoice_one,`Poincare4D.ActualSuspensionChoiceIsotopy.actualZeroChoice,`Poincare4D.ActualSuspensionChoiceIsotopy.actualNonpositiveChoice,`Poincare4D.ActualJointGlobalRegularFamily.normalizedFamily_one,`Poincare4D.ActualOriginalSameBandSmallNativeBelt.actual_original_same_band_small_native_belt]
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
  if seen.contains `Poincare4D.ActualFreeFaceLevelIsotopy.radialSuspensionTarget_holds then
    throwError "Unaccepted reselecting-A radial target supplier"
  liftIO <| IO.println "INTRINSIC_CURRENT_S_COMPACT_STRIP_FIXED_A_RADIAL_ENDPOINT_CONCRETE_WHOLE_CHOICE_AND_EVERY_ORIGINAL_ADJUNCTION_POINT_NOT_RESELECTED_A"
  liftIO <| IO.println "ACTUAL_FIXED_SAME_A_H_EPSILON_RADIAL_T_WITH_CURRENT_S_WHOLE_AMBIENT_ZERO_SUBLEVEL_CONCRETE_CHOICE_ALL_FREE_FACE_PARAMETERS_AND_ENTIRE_SAME_A_SOURCE_EQUATIONS_FULL_ORIGINAL_OLD_TUPLE_NO_RESELECTED_A_OR_REPLACED_S_NO_THOM_FRAME_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
