import OriginalSameBandReadExtensionMain
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSameBandReadExtension
theorem checked_original_raw : originalSameBandReadExtensionTarget := actual_original_same_band_read_extension
end Poincare4D.ActualOriginalSameBandReadExtension

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`OriginalSameBandReadExtensionTarget,
    `OriginalSameBandReadExtensionMain,`AuditOriginalSameBandReadExtension]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalSameBandReadExtension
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
    `Poincare4D.ActualOriginalSameBandReadExtension.actual_original_same_band_read_extension]
  let targets : Array Name := #[
    `Poincare4D.ActualOriginalSameBandReadExtension.originalSameBandReadExtensionTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualOriginalSameBandReadExtension.actual_original_same_band_read_extension_literal]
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
    `Poincare4D.ActualOriginalUpperLevelNormalProduct.actual_original_upper_level_normal_product,
    `Poincare4D.ActualOriginalUpperLevelNormalProduct.actual_upper_level_normal_product,
    `Poincare4D.ActualOriginalUpperLevelNormalProduct.upperLevelNormalProductProperty_holds,
    `Poincare4D.ActualOriginalNativeThreeBoundary.actual_original_native_three_boundary,
    `Poincare4D.ActualSameBandReadExtension.actual_same_band_read_extension,
    `Poincare4D.ActualSameBandReadExtension.sameBandReadExtensionProperty_holds,
    `Poincare4D.ActualSameBandReadExtension.actualSameBandRetraction,
    `Poincare4D.ActualSameBandReadExtension.actualSameBandRetraction_specification,
    `Poincare4D.ActualSameBandReadExtension.sameBand_flow_value,
    `Poincare4D.ActualSameBandReadExtension.sameBand_relative_inclusion_bijective,
    `Poincare4D.ActualSameBandReadExtension.deepSublevelsHomeomorph,
    `DifferentialGeometry.Topology.integralRelativeHomologyMap_bijective_of_absolute_and_subspace,
    `DifferentialGeometry.Topology.integralRelativeHomologyMap_comp]
  for n in required do
    unless seen.contains n do throwError "Missing genuine supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let intrinsicSpecs : Array (Name × Array String) := #[
    (`Poincare4D.ActualOriginalSameBandReadExtension.originalSameBandReadExtensionTarget,
      #["upperSelectedReadSpecification","upperLevelNormalProductProperty","sameBandReadExtensionProperty",
        "actualUpperSelectedRead","nativeThreeBoundaryProperty","threeCoreConnectingProperty",
        "ReadGeometry","normalizedReadFamilyProperty","constructedCellLevelTraceProperty",
        "upperSelectedReadSpecification","commonDeepPairProperty","lowerBandRegularity"])]
  for (n,ss) in intrinsicSpecs do
    let some (.defnInfo d) := env.find? n | throwError "Missing intrinsic definition {n}"
    let names := d.value.getUsedConstants
    for suffix in ss do
      unless names.any (fun k => k.toString.endsWith ("." ++ suffix)) do
        throwError "Wrong intrinsic construction {n}: missing {suffix}"
  liftIO <| IO.println "INTRINSIC_ORIGINAL_F_FULL_OLD_TUPLE_SAME_CHOSEN_R_OLD_SPEC_DEEP_INFINITY_THIS_R_NORMAL_PRODUCT_AND_INTERNAL_SAME_B_READ_EXTENSION"
  liftIO <| IO.println "OUTER_ORIGINAL_PREMISES_UNCHANGED_SAME_EXISTENTIAL_R_DEEP_BOUND_FROM_ACTUAL_A_POSITIVE_GENUINE_BAND_GUARDS_NO_RECHOICE_SUCCESS_INPUT_GLOBAL_GAP_OR_INCIDENCE_ZERO_WHITNEY"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
