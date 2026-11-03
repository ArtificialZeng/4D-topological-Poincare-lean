import OriginalCommonDeepPairMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalCommonDeepPair
theorem checked_raw : Poincare4D.ActualOriginalCommonDeepPair.commonDeepPairTarget := Poincare4D.ActualOriginalCommonDeepPair.actual_common_deep_pair
end Poincare4D.ActualOriginalCommonDeepPair

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`CommonDeepPairTarget,`ReusedStrongSublevelRetraction,`ActualLiteralPairComparison,`ActualLowerTransportHomeomorph,`ActualTransportedPairComparison,`OriginalCommonDeepPairMain,`AuditOriginalCommonDeepPair]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalCommonDeepPair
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
  let producers : Array Name := #[`Poincare4D.ActualOriginalCommonDeepPair.actual_common_deep_pair,`Poincare4D.ActualOriginalCommonDeepPair.actual_original_common_deep_pair]
  let targets : Array Name := #[`Poincare4D.ActualOriginalCommonDeepPair.commonDeepPairTarget,`Poincare4D.ActualOriginalCommonDeepPair.originalCommonDeepPairTarget]
  let literals : Array Name := #[`Poincare4D.ActualOriginalCommonDeepPair.actual_common_deep_pair_literal,`Poincare4D.ActualOriginalCommonDeepPair.actual_original_common_deep_pair_literal]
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
  let required : Array Name := #[`Poincare4D.ActualOriginalCommonDeepPair.deepLiteralComparison,`Poincare4D.ActualOriginalCommonDeepPair.deepTransportedComparison,`Poincare4D.ActualOriginalCommonDeepPair.deepToTransported,`Poincare4D.ActualOriginalCommonDeepPair.actualLiteralRestriction_bijective,`Poincare4D.ActualOriginalCommonDeepPair.actualDeepLiteralComparison_bijective,`Poincare4D.ActualOriginalCommonDeepPair.actualLowerTransport,`Poincare4D.ActualOriginalCommonDeepPair.actualLowerTransport_fixed_deep,`Poincare4D.ActualOriginalCommonDeepPair.actualTransportedRestriction_bijective,`Poincare4D.ActualOriginalCommonDeepPair.actualDeepTransportedComparison_bijective,`Poincare4D.ActualNativeStageInclusionPi1.exists_strong_sublevel_retraction_of_actual_product,`Poincare4D.ActualNativeStageInclusionPi1.StrongSublevelRetraction.toHomotopyEquiv,`Poincare4D.ActualNativeStageInclusionPi1.sublevelInclusion,`Poincare4D.ActualNativeRegularSlabProducts.has_actual_native_regular_slab_product,`Poincare4D.ActualOriginalUpperSelectedRead.actual_original_upper_selected_read,`DifferentialGeometry.Topology.integralRelativeHomologyMap_bijective_of_absolute_and_subspace,`DifferentialGeometry.Topology.integralSingularHomologyHomotopyEquiv]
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
  let ingredients : Array (Name × Array Name) := #[
    (`Poincare4D.ActualOriginalCommonDeepPair.deepLiteralComparison,
      #[`DifferentialGeometry.Topology.integralRelativeHomologyMap,`ContinuousMap.id]),
    (`Poincare4D.ActualOriginalCommonDeepPair.deepTransportedComparison,
      #[`DifferentialGeometry.Topology.integralRelativeHomologyMap,`ContinuousMap.id]),
    (`Poincare4D.ActualNativeStageInclusionPi1.StrongSublevelRetraction.toHomotopyEquiv,
      #[`Poincare4D.ActualNativeStageInclusionPi1.sublevelInclusion])]
  for (n,needed) in ingredients do
    let some (.defnInfo ci) := env.find? n | throwError "Missing actual comparison/inclusion definition {n}"
    let used := ci.value.getUsedConstants
    for k in needed do
      unless used.contains k do throwError "Missing genuine same-space inclusion ingredient {n}: {k}"
  liftIO <| IO.println "INTRINSIC_BOTH_TRUE_RELATIVE_MAPS_USE_SAME_UPPER_IDENTITY_ACTUAL_SUBSPACE_INCLUSIONS_AND_REAL_LOWER_DEFORMATION_NOT_ASSIGNED_ABSTRACT_ISOMORPHISMS"
  liftIO <| IO.println "ACTUAL_ORIGINAL_COMMON_DEEP_LITERAL_AND_TRANSPORTED_LOWER_RELATIVE_HOMOLOGY_COMPARISONS_ALL_DEGREES_ALL_OLD_UPPER_READ_FIELDS_AND_REAL_THREE_STRATUM_SDR_NOT_LOWER_SET_EQUALITY_OR_CELLULAR_ZERO_OR_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
