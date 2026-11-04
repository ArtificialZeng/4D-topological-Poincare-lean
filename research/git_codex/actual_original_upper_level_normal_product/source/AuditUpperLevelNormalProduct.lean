import OriginalUpperLevelNormalProductMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUpperLevelNormalProductGate
theorem checked_raw : Poincare4D.ActualOriginalUpperLevelNormalProduct.upperLevelNormalProductTarget := Poincare4D.ActualOriginalUpperLevelNormalProduct.actual_upper_level_normal_product
end Poincare4D.ActualUpperLevelNormalProductGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`UpperLevelNormalProductTarget,`UpperLevelNormalProductCore,`OriginalUpperLevelNormalProductMain,`AuditUpperLevelNormalProduct]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditUpperLevelNormalProduct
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
  let producers : Array Name := #[`Poincare4D.ActualOriginalUpperLevelNormalProduct.actual_upper_level_normal_product,`Poincare4D.ActualOriginalUpperLevelNormalProduct.actual_original_upper_level_normal_product]
  let targets : Array Name := #[`Poincare4D.ActualOriginalUpperLevelNormalProduct.upperLevelNormalProductTarget,`Poincare4D.ActualOriginalUpperLevelNormalProduct.originalUpperLevelNormalProductTarget]
  let literals : Array Name := #[`Poincare4D.ActualOriginalUpperLevelNormalProduct.actual_upper_level_normal_product_literal,`Poincare4D.ActualOriginalUpperLevelNormalProduct.actual_original_upper_level_normal_product_literal]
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
  let required : Array Name := #[`Poincare4D.ActualOriginalUpperLevelNormalProduct.sphereProductHomeomorph,`Poincare4D.ActualOriginalUpperLevelNormalProduct.levelSliceHomeomorph,`Poincare4D.ActualOriginalUpperLevelNormalProduct.normalLevelOpen,`Poincare4D.ActualOriginalUpperLevelNormalProduct.upperLevelInclusion,`Poincare4D.ActualOriginalUpperLevelNormalProduct.closedPositiveSphere,`Poincare4D.ActualOriginalUpperLevelNormalProduct.closedDiskRead_closedCore,`Poincare4D.ActualOriginalUpperLevelNormalProduct.upperLevelNormalProductProperty_holds,`Poincare4D.ActualOriginalUpperSelectedRead.actualUpperSelectedRead_specification,`Poincare4D.ActualOriginalHandleBoundary.coreBoundarySphere,`Poincare4D.ActualOriginalNativeThreeBoundary.actual_original_native_three_boundary,`Poincare4D.ActualConstructedCellLevelTrace.actual_constructed_cell_level_trace,`Homeomorph.subtype,`Continuous.isClosedEmbedding]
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
  let intrinsicSpecs : Array (Name × Array String) := #[
    (`Poincare4D.ActualOriginalUpperLevelNormalProduct.upperLevelNormalProductProperty,#["upperLevelInclusion","upperSelectedPoint","closedCore","closedPositiveSphere","IsClosedEmbedding"]),
    (`Poincare4D.ActualOriginalUpperLevelNormalProduct.sphereProductHomeomorph,#["closedPositiveSphere","coreBoundarySphere"]),
    (`Poincare4D.ActualOriginalUpperLevelNormalProduct.levelSliceHomeomorph,#["upperLevelInclusion"]),
    (`Poincare4D.ActualOriginalUpperLevelNormalProduct.upperLevelNormalProductTarget,#["constructedCellLevelTraceProperty","upperSelectedReadSpecification","upperLevelNormalProductProperty"]),
    (`Poincare4D.ActualOriginalUpperLevelNormalProduct.originalUpperLevelNormalProductTarget,#["commonDeepPairProperty","normalizedReadFamilyProperty","constructedCellLevelTraceProperty","upperLevelNormalProductProperty","threeCoreConnectingProperty","nativeThreeBoundaryProperty","actualUpperSelectedRead"])]
  for (n,ss) in intrinsicSpecs do
    let some (.defnInfo d) := env.find? n | throwError "Missing actual intrinsic definition {n}"
    for suffix in ss do
      unless d.value.getUsedConstants.any (fun k=>k.toString.endsWith ("." ++ suffix)) do
        throwError "Intrinsic actual level normal product {n} missing {suffix}"
  liftIO <| IO.println "INTRINSIC_ACTUAL_LEVEL_INCLUSION_SELECTED_CELL_READ_AND_COMPLETE_FINITE_SPHERE_FIBRES_SAME_FULL_ORIGINAL_TUPLE_NO_ASSIGNED_NORMAL_TUBE"
  liftIO <| IO.println "ACTUAL_ORIGINAL_UPPER_LEVEL_OPEN_NORMAL_PRODUCT_ENTIRE_FINITE_VALUE_LOCUS_SAME_PARAMETERS_FULL_SPHERICAL_FIBRES_AND_CLOSED_EMBEDDINGS_ALL_OLD_WITNESSES_NOT_NATIVE_SMOOTH_BELT_RADIUS_OR_INCIDENCE_OR_WHITNEY"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
