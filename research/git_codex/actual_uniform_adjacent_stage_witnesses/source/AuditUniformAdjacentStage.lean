import UniformAdjacentStageMain
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUniformAdjacentStageWitnesses
theorem checked_raw : Poincare4D.ActualUniformAdjacentStageWitnesses.uniformAdjacentStageRowsTarget := Poincare4D.ActualUniformAdjacentStageWitnesses.actual_uniform_adjacent_stage_rows
end Poincare4D.ActualUniformAdjacentStageWitnesses

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`UniformAdjacentStageTarget,`UniformAdjacentBandGeometry,`UniformAdjacentRows,`UniformAdjacentStageMain,`AuditUniformAdjacentStage]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditUniformAdjacentStage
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
  let producers : Array Name := #[`Poincare4D.ActualUniformAdjacentStageWitnesses.actual_uniform_adjacent_stage_band,`Poincare4D.ActualUniformAdjacentStageWitnesses.actual_uniform_adjacent_stage_rows]
  let targets : Array Name := #[`Poincare4D.ActualUniformAdjacentStageWitnesses.uniformAdjacentStageBandTarget,`Poincare4D.ActualUniformAdjacentStageWitnesses.uniformAdjacentStageRowsTarget]
  let literals : Array Name := #[`Poincare4D.ActualUniformAdjacentStageWitnesses.actual_uniform_adjacent_stage_band_literal,`Poincare4D.ActualUniformAdjacentStageWitnesses.actual_uniform_adjacent_stage_rows_literal]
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
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial actual closure {n}"
      if let some imp := Lean.Compiler.getImplementedBy? env n then
        let some i := env.getModuleIdxFor? n | throwError "Unowned implementation mapping {n}"
        let m := env.header.moduleNames[i.toNat]!
        unless m.toString.startsWith "Init." || m.toString.startsWith "Lean." do
          throwError "Replaced mathematical closure {m} {n} {imp}"
        liftIO <| IO.println s!"INHERITED_CORE_IMPLEMENTATION {m} {n} {imp}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[`Poincare4D.ActualUniformAdjacentStageWitnesses.selected_gap_le_critical_value,`Poincare4D.ActualUniformAdjacentStageWitnesses.uniformAdjacentStageBandTarget_holds,`Poincare4D.ActualUniformAdjacentStageWitnesses.fixedSameBandReadFacts,`Poincare4D.ActualUniformAdjacentStageWitnesses.uniformRowsProperty_holds,`Poincare4D.ActualUniformAdjacentStageWitnesses.uniformAdjacentStageRowsTarget_holds,`Poincare4D.ActualOriginalAdjacentStageRead.exists_stage_witness,`Poincare4D.ActualOriginalAdjacentStageRead.stage_witness_rho_le,`Poincare4D.ActualOriginalAdjacentStageRead.stage_witness_chosen_read,`Poincare4D.ActualJointRoundingContract.JointRoundings.small,`Poincare4D.ActualJointRoundingContract.JointRoundings.cut_eq,`Poincare4D.FiniteCommonCriticalAttachments.value_strictMono,`Poincare4D.FiniteCommonCriticalAttachments.value_mem,`Poincare4D.FiniteCommonCriticalAttachments.value_interior,`Poincare4D.FiniteCommonCriticalAttachments.adjacent_values,`Poincare4D.HCAllStrataCriticalValueContract.exact_membership_checkpoint,`Poincare4D.RegularChartFamilyRefinement.selectedSphereChart,`Poincare4D.RegularMorseSphereLevels.RegularSphereChart.regular,`Poincare4D.RegularMorseSphereLevels.regularSphereChart_levels,`Poincare4D.ActualIsolatedCriticalValueGap.original_bottom_restriction_eq,`Poincare4D.ActualIsolatedCriticalValueGap.original_top_restriction_eq,`Poincare4D.ActualRefinedAdjacentCountBand.actual_small_level_lt_old,`Poincare4D.ActualRefinedAdjacentCountBand.actual_old_three_lt_cut,`Poincare4D.RegularLevelSmoothTransport.originalRegularBand,`Poincare4D.RegularLevelSmoothTransport.exists_actual_smooth_level_transport,`Poincare4D.ActualSameBandReadExtension.actualSameBandRetraction,`Poincare4D.ActualSameBandReadExtension.actualSameBandRetraction_specification,`Poincare4D.ActualSameBandReadExtension.sameBandDeepInclusion,`Poincare4D.ActualSameBandReadExtension.sameBand_relative_inclusion_bijective,`DifferentialGeometry.Topology.integralRelativeHomologyMap_comp]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #[]
  let some (.defnInfo rr) := env.find? `Poincare4D.ActualUniformAdjacentStageWitnesses.uniformRowsProperty | throwError "Missing full row property"
  for n in #[`Poincare4D.ActualSameBandReadExtension.actualSameBandRetraction,
      `Poincare4D.ActualOriginalAdjacentStageRead.ChosenStageRead,
      `Poincare4D.ActualOriginalAdjacentStageRead.BandReadFacts] do
    unless rr.value.getUsedConstants.contains n do throwError "Uniform rows lost fixed geometric retraction/full original facts {n}"
  liftIO <| IO.println "INTRINSIC_ONE_ACTUAL_SAME_B_RETRACTION_BEFORE_WHOLE_ROW_FAMILY_FULL_OLD_CHOSEN_READ_AND_BAND_FACTS_NO_SUCCESS_INPUT"
  liftIO <| IO.println "ACTUAL_ORIGINAL_UNIFORM_STAGES_B_BEFORE_ALL_POINTS_EMPTY_ELIGIBLE_FAMILIES_ALL_THREE_STRATA_GAP_ONE_RETRACTION_ALL_ROWS_NOT_C2_BASIS_SIGN_OR_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
