import SameBandReadExtensionMain
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameBandReadExtension
theorem checked_raw_retraction : sameBandSublevelRetractionTarget := actual_same_band_sublevel_retraction
theorem checked_raw_read : sameBandReadExtensionTarget := actual_same_band_read_extension
end Poincare4D.ActualSameBandReadExtension

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`SameBandReadExtensionTarget,`SameBandDeformation,`SameBandReadHomology,
    `SameBandReadExtensionMain,`AuditSameBandReadExtension]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSameBandReadExtension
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
  let producers : Array Name := #[
    `Poincare4D.ActualSameBandReadExtension.actual_same_band_sublevel_retraction,
    `Poincare4D.ActualSameBandReadExtension.actual_same_band_read_extension]
  let targets : Array Name := #[
    `Poincare4D.ActualSameBandReadExtension.sameBandSublevelRetractionTarget,
    `Poincare4D.ActualSameBandReadExtension.sameBandReadExtensionTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualSameBandReadExtension.actual_same_band_sublevel_retraction_literal,
    `Poincare4D.ActualSameBandReadExtension.actual_same_band_read_extension_literal]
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
  let required : Array Name := #[
    `Poincare4D.ActualSameBandReadExtension.sameBand_flow_value,
    `Poincare4D.ActualSameBandReadExtension.sameBand_retract_level,
    `Poincare4D.ActualSameBandReadExtension.sameBandRetract,
    `Poincare4D.ActualSameBandReadExtension.sameBandDeformation,
    `Poincare4D.ActualSameBandReadExtension.actualSameBandRetraction,
    `Poincare4D.ActualSameBandReadExtension.actualSameBandRetraction_specification,
    `Poincare4D.ActualSameBandReadExtension.sameBandDeepInclusion,
    `Poincare4D.ActualSameBandReadExtension.deepSublevelsHomeomorph,
    `Poincare4D.ActualSameBandReadExtension.sameBand_relative_inclusion_bijective,
    `Poincare4D.ActualSameBandReadExtension.sameBandReadExtensionProperty_holds,
    `Poincare4D.RegularLevelSmoothTransport.SmoothRegularFlow.flow,
    `Poincare4D.RegularLevelSmoothTransport.SmoothRegularFlow.zero,
    `Poincare4D.RegularLevelSmoothTransport.SmoothRegularFlow.add,
    `Poincare4D.RegularLevelSmoothTransport.SmoothRegularFlow.smooth,
    `Poincare4D.RegularLevelSmoothTransport.SmoothRegularFlow.ends,
    `Poincare4D.RegularLevelSmoothTransport.SmoothRegularFlow.value,
    `Poincare4D.RegularLevelSmoothTransport.SmoothTransportFamily.apply_flow,
    `Poincare4D.RegularLevelSmoothTransport.SmoothTransportFamily.inverse_flow,
    `Poincare4D.RegularLevelSmoothTransport.SmoothTransportFamily.maps,
    `Poincare4D.ActualNativeStageInclusionPi1.sublevelInclusion,
    `Poincare4D.ActualNativeStageInclusionPi1.StrongSublevelRetraction.toHomotopyEquiv,
    `DifferentialGeometry.Topology.integralSingularHomologyHomotopyEquiv,
    `DifferentialGeometry.Topology.integralRelativeHomologyMap_bijective_of_absolute_and_subspace,
    `DifferentialGeometry.Topology.integralRelativeHomologyMap_comp]
  for n in required do
    unless seen.contains n do throwError "Missing genuine supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  if seen.contains `Poincare4D.ActualNativeStageInclusionPi1.exists_strong_sublevel_retraction_of_actual_product then
    throwError "Unrelated independently-extracted old flow/SDR producer substituted for SAME B"
  let intrinsicSpecs : Array (Name × Array String) := #[
    (`Poincare4D.ActualSameBandReadExtension.sameBandRetractionSpecification,
      #["flow","maps","retract","deformation"]),
    (`Poincare4D.ActualSameBandReadExtension.actualSameBandRetraction,
      #["sameBandRetract","sameBandDeformation"]),
    (`Poincare4D.ActualSameBandReadExtension.sameBandRetract,#["flow"]),
    (`Poincare4D.ActualSameBandReadExtension.sameBandDeformation,#["flow"]),
    (`Poincare4D.ActualSameBandReadExtension.sameBandReadExtensionProperty,
      #["sameBandRetractionSpecification","bandDeepSubset","sublevelInclusion","integralRelativeHomologyMap"]),
    (`Poincare4D.ActualSameBandReadExtension.deepSublevelsHomeomorph,#["sublevelInclusion"])]
  for (n,ss) in intrinsicSpecs do
    let some (.defnInfo d) := env.find? n | throwError "Missing intrinsic definition {n}"
    let names := d.value.getUsedConstants
    for suffix in ss do
      unless names.any (fun k => k.toString.endsWith ("." ++ suffix)) do
        throwError "Wrong intrinsic construction {n}: missing {suffix}"
  liftIO <| IO.println "INTRINSIC_SAME_B_VARIABLE_TIME_FULL_SUBLEVEL_STRONG_DEFORMATION_BOTH_LEVEL_INVERSES_ACTUAL_EARLIER_READ_ALL_N_RELATIVE_INCLUSION_AND_READ_SQUARE"
  liftIO <| IO.println "NO_UNRELATED_OLD_PHI_PRODUCER_FULL_G_RATE_FROM_ACTUAL_B_ONLY_BELOW_ALPHA_ZERO_TIME_ALPHA_EQ_BETA_INCLUDED_ORIGINAL_ONLY_APPLICATION_PENDING_NOT_GLOBAL_GAP_OR_INCIDENCE_ZERO_WHITNEY"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
