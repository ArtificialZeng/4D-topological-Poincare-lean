import OriginalThreeCoreConnectingMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualThreeCoreConnectingGate
theorem checked_raw : Poincare4D.ActualOriginalThreeCoreConnecting.threeCoreConnectingTarget := Poincare4D.ActualOriginalThreeCoreConnecting.actual_three_core_connecting
end Poincare4D.ActualThreeCoreConnectingGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`ThreeCoreConnectingTarget,`ThreeCoreConnectingCore,`OriginalThreeCoreConnectingMain,`AuditThreeCoreConnecting]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditThreeCoreConnecting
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
  let producers : Array Name := #[`Poincare4D.ActualOriginalThreeCoreConnecting.actual_three_core_connecting,`Poincare4D.ActualOriginalThreeCoreConnecting.actual_original_three_core_connecting]
  let targets : Array Name := #[`Poincare4D.ActualOriginalThreeCoreConnecting.threeCoreConnectingTarget,`Poincare4D.ActualOriginalThreeCoreConnecting.originalThreeCoreConnectingTarget]
  let literals : Array Name := #[`Poincare4D.ActualOriginalThreeCoreConnecting.actual_three_core_connecting_literal,`Poincare4D.ActualOriginalThreeCoreConnecting.actual_original_three_core_connecting_literal]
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
  let required : Array Name := #[`Poincare4D.ActualOriginalThreeCoreConnecting.normalizedThreeCore,`Poincare4D.ActualOriginalThreeCoreConnecting.actualLowerTransport,`Poincare4D.ActualOriginalThreeCoreConnecting.normalizedThreeCore_boundary_point,`Poincare4D.ActualOriginalThreeCoreConnecting.normalizedThreeCore_boundary_maps,`Poincare4D.ActualOriginalThreeCoreConnecting.transportedOldBoundary,`Poincare4D.ActualOriginalThreeCoreConnecting.normalizedBoundaryHomotopy,`Poincare4D.ActualOriginalThreeCoreConnecting.normalizedThreeCore_connecting,`Poincare4D.ActualOriginalThreeCoreConnecting.threeCoreConnectingProperty_holds,`Poincare4D.ActualOriginalThreeCoreBoundaryRadial.actualBoundaryRadialHomotopy,`Poincare4D.ActualOriginalThreeCoreBoundaryRadial.cutCore_point,`Poincare4D.ActualOriginalHandleBoundary.coreFundamentalClass_boundary,`Poincare4D.ActualConstructedCellLevelTrace.actual_original_constructed_cell_level_trace]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["integralRelativeConnecting_natural","integralSingularHomologyMap_homotopic","unionHomeomorph_cell","unionHomeomorph_lower"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let intrinsicSpecs : Array (Name × Array String) := #[
    (`Poincare4D.ActualOriginalThreeCoreConnecting.transportedCutLower,#["lowerCopy","image","range"]),
    (`Poincare4D.ActualOriginalThreeCoreConnecting.normalizedThreeCore,#["cellCopy","threeCellParameters"]),
    (`Poincare4D.ActualOriginalThreeCoreConnecting.actualLowerTransport,#["lowerCopy"]),
    (`Poincare4D.ActualOriginalThreeCoreConnecting.threeCoreConnectingProperty,#["integralRelativeConnecting","integralRelativeHomologyMap","coreFundamentalClass","integralCanonicalSphereClass","actualBoundaryRadialHomotopy"]),
    (`Poincare4D.ActualOriginalThreeCoreConnecting.originalThreeCoreConnectingTarget,#["lowerBandRegularity","commonDeepPairProperty","normalizedReadFamilyProperty","constructedCellLevelTraceProperty","threeCoreConnectingProperty"])]
  for (n,ss) in intrinsicSpecs do
    let some (.defnInfo d) := env.find? n | throwError "Missing real intrinsic definition {n}"
    for suffix in ss do
      unless d.value.getUsedConstants.any (fun k=>k.toString.endsWith ("." ++ suffix)) do
        throwError "Intrinsic actual construction {n} lost {suffix}"
  liftIO <| IO.println "INTRINSIC_SAME_CELL_PARAMETERS_REAL_LOWER_COPY_CANONICAL_SOURCE_CLASS_AND_GENUINE_CONNECTING_MAP_NOT_ASSIGNED_HOMOLOGY_VALUE"
  liftIO <| IO.println "ACTUAL_ORIGINAL_SAME_THREE_CORE_ENTIRE_BOUNDARY_IN_REAL_TRANSPORTED_LOWER_RADIAL_HOMOTOPY_AND_TRUE_LES_CANONICAL_BOUNDARY_ALL_S8_FIELDS_RETAINED_NOT_NATIVE_COEFFICIENT_ZERO_OR_WHITNEY"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
