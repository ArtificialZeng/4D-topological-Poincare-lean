import OriginalCellularReadNormalizationMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalCellularReadNormalization
theorem checked_raw : Poincare4D.ActualOriginalCellularReadNormalization.normalizedReadFamilyTarget := Poincare4D.ActualOriginalCellularReadNormalization.actual_normalized_read_family
end Poincare4D.ActualOriginalCellularReadNormalization

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`CellularReadNormalizationTarget,`ActualReadMaps,`RelativeImageZero,`ActualMarkedSourceCore,`ActualSameCoreRead,`ActualCrossCellRead,`OriginalCellularReadNormalizationMain,`AuditOriginalCellularReadNormalization]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalCellularReadNormalization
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
  let producers : Array Name := #[`Poincare4D.ActualOriginalCellularReadNormalization.actual_normalized_read_family,`Poincare4D.ActualOriginalCellularReadNormalization.actual_original_normalized_read_family]
  let targets : Array Name := #[`Poincare4D.ActualOriginalCellularReadNormalization.normalizedReadFamilyTarget,`Poincare4D.ActualOriginalCellularReadNormalization.originalNormalizedReadFamilyTarget]
  let literals : Array Name := #[`Poincare4D.ActualOriginalCellularReadNormalization.actual_normalized_read_family_literal,`Poincare4D.ActualOriginalCellularReadNormalization.actual_original_normalized_read_family_literal]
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
  let required : Array Name := #[`Poincare4D.ActualOriginalCellularReadNormalization.literalTransportEquiv,`Poincare4D.ActualOriginalCellularReadNormalization.readOnLiteral,`Poincare4D.ActualOriginalCellularReadNormalization.sourceCoreOnLiteral,`Poincare4D.ActualOriginalCellularReadNormalization.actualReadMapsTo,`Poincare4D.ActualOriginalCellularReadNormalization.actualMarkedSourceCore,`Poincare4D.ActualOriginalCellularReadNormalization.actualSourceCoreMap,`Poincare4D.ActualOriginalCellularReadNormalization.actualSourceCoreMap_boundary_maps,`Poincare4D.ActualOriginalCellularReadNormalization.actualSameCoreRead_bijective,`Poincare4D.ActualOriginalCellularReadNormalization.relativeChainMap_zero_of_image_subspace,`Poincare4D.ActualOriginalCellularReadNormalization.relativeHomologyMap_zero_of_image_subspace,`Poincare4D.ActualOriginalCellularReadNormalization.differentCore_read_infty,`Poincare4D.ActualOriginalCellularReadNormalization.differentCore_literal_pair_zero,`Poincare4D.ActualOriginalCellularReadNormalization.literal_read_core_composition,`Poincare4D.ActualOriginalCommonDeepPair.actual_original_common_deep_pair,`Poincare4D.ActualOriginalCommonDeepPair.deepLiteralComparison,`Poincare4D.ActualOriginalCommonDeepPair.deepTransportedComparison,`Poincare4D.ActualOriginalCommonDeepPair.actualDeepLiteralComparison_bijective,`Poincare4D.ActualOriginalCommonDeepPair.actualDeepTransportedComparison_bijective,`Poincare4D.ActualOriginalUpperSelectedRead.actualUpperSelectedRead_closed_cell,`Poincare4D.ActualOriginalUpperSelectedRead.actualUpperSelectedRead_lower,`Poincare4D.ActualOriginalSelectedCellCollapse.selectedPhysical_lower_iff,`Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceCoreRelativeRead_bijective,`Poincare4D.OriginalSmoothSphereTubes.indexTwoChart]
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
    (`Poincare4D.ActualOriginalCellularReadNormalization.literalTransportEquiv,
      #[`Poincare4D.ActualOriginalCommonDeepPair.deepLiteralComparison,
        `Poincare4D.ActualOriginalCommonDeepPair.deepTransportedComparison]),
    (`Poincare4D.ActualOriginalCellularReadNormalization.sourceCoreOnLiteral,
      #[`DifferentialGeometry.Topology.integralRelativeHomologyMap,
        `Poincare4D.ActualOriginalCellularReadNormalization.literalTransportEquiv]),
    (`Poincare4D.ActualOriginalCellularReadNormalization.readOnLiteral,
      #[`DifferentialGeometry.Topology.integralRelativeHomologyMap,
        `Poincare4D.ActualOriginalUpperSelectedRead.actualUpperSelectedRead,
        `Poincare4D.ActualOriginalCellularReadNormalization.literalTransportEquiv]),
    (`Poincare4D.ActualOriginalCellularReadNormalization.actualSourceCoreMap,
      #[`Poincare4D.ActualOriginalUpperSelectedRead.upperSelectedPoint])]
  for (n,needed) in ingredients do
    let some (.defnInfo ci) := env.find? n | throwError "Missing actual normalization definition {n}"
    let used := ci.value.getUsedConstants
    for k in needed do
      unless used.contains k do throwError "Missing genuine original pair/core ingredient {n}: {k}"
  liftIO <| IO.println "INTRINSIC_GENUINE_ORIGINAL_LITERAL_PAIR_CORE_AND_READ_FROM_REAL_PAIR_MAPS_AND_ACTUAL_COMMON_DEEP_EQUIVALENCE_NO_ASSIGNED_DIAGONAL_OR_CROSS_COEFFICIENT"
  liftIO <| IO.println "ACTUAL_ORIGINAL_SAME_TWO_CELL_SOURCE_CORE_READ_COMPOSITE_ISO_AND_ENTIRE_DIFFERENT_CELL_ZERO_ON_LITERAL_LOWER_PAIR_ALL_OLD_FIELDS_RETAINED_NOT_FULL_BASIS_OR_ORIGINAL_THREE_HANDLE_INCIDENCE_OR_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
