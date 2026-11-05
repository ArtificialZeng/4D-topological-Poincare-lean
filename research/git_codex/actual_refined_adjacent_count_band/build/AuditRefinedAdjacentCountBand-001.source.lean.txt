import RefinedAdjacentCountBandMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRefinedAdjacentCountBand
theorem checked_raw : Poincare4D.ActualRefinedAdjacentCountBand.refinedAdjacentCountBandTarget := Poincare4D.ActualRefinedAdjacentCountBand.actual_refined_adjacent_count_band
end Poincare4D.ActualRefinedAdjacentCountBand

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`RefinedAdjacentCountBandTarget,`RefinedAdjacentGapGeometry,`RefinedAdjacentCountBandCore,`RefinedAdjacentCountBandMain,`AuditRefinedAdjacentCountBand]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditRefinedAdjacentCountBand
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
  let producers : Array Name := #[`Poincare4D.ActualRefinedAdjacentCountBand.actual_refined_adjacent_count_band]
  let targets : Array Name := #[`Poincare4D.ActualRefinedAdjacentCountBand.refinedAdjacentCountBandTarget]
  let literals : Array Name := #[`Poincare4D.ActualRefinedAdjacentCountBand.actual_refined_adjacent_count_band_literal]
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
  let required : Array Name := #[`Poincare4D.ActualRefinedAdjacentCountBand.selected_gap_le_other,`Poincare4D.ActualRefinedAdjacentCountBand.actual_small_level_lt_old,`Poincare4D.ActualRefinedAdjacentCountBand.actual_old_three_lt_cut,`Poincare4D.ActualRefinedAdjacentCountBand.castTwo_radius,`Poincare4D.ActualRefinedAdjacentCountBand.castThree_height,`Poincare4D.ActualRefinedAdjacentCountBand.refinedAdjacentCountBandTarget_holds,`Poincare4D.RegularChartFamilyRefinement.refinedJointFamily,`Poincare4D.RegularChartFamilyRefinement.selectedSphereChart,`Poincare4D.RegularMorseSphereLevels.regularSphereChart_levels,`Poincare4D.FiniteCommonCriticalAttachments.value_strictMono,`Poincare4D.FiniteCommonCriticalAttachments.value_interior,`Poincare4D.FiniteCommonCriticalAttachments.adjacent_values,`Poincare4D.HCAllStrataCriticalValueContract.exact_membership_checkpoint,`Poincare4D.RegularLevelSmoothTransport.exists_actual_smooth_level_transport,`Poincare4D.ActualModelZeroCocoreAxis.actual_model_zero_cocore_axis]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["originalRegularBand"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "INTRINSIC_ACTUAL_REFINED_F_ORIGINAL_GAP_BOUND_CURRENT_SMALL_AND_OLD_NATIVE_LEVELS_ALL_STRATA_REGULARITY_AND_COMPLETE_TRANSPORT_INTERNAL_SUPPLY"
  liftIO <| IO.println "ACTUAL_REFINED_SAME_F_ADJACENT_ALL_THREE_STRATA_TRUE_REGULAR_COUNT_BAND_ALL_CURRENT_AND_OLD_NATIVE_LEVELS_ACTUAL_COMPLETE_SAME_B_NO_SUCCESSFUL_BAND_OR_ORDER_PREMISES_NOT_OLD_ARBITRARY_F_A_ROLE_COEFFICIENT_WHITNEY"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
