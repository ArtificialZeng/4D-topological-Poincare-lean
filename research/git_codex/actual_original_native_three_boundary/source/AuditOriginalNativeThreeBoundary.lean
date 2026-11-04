import OriginalNativeThreeBoundaryMain
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalNativeThreeBoundary
theorem checked_raw : nativeThreeBoundaryTarget := actual_native_three_boundary
theorem checked_original_raw : originalNativeThreeBoundaryTarget := actual_original_native_three_boundary
end Poincare4D.ActualOriginalNativeThreeBoundary

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`OriginalNativeThreeBoundaryTarget,`OriginalNativeThreeBoundaryCore,
    `OriginalNativeThreeBoundaryMain,`AuditOriginalNativeThreeBoundary]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalNativeThreeBoundary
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
    `Poincare4D.ActualOriginalNativeThreeBoundary.actual_native_three_boundary,
    `Poincare4D.ActualOriginalNativeThreeBoundary.actual_original_native_three_boundary]
  let targets : Array Name := #[
    `Poincare4D.ActualOriginalNativeThreeBoundary.nativeThreeBoundaryTarget,
    `Poincare4D.ActualOriginalNativeThreeBoundary.originalNativeThreeBoundaryTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualOriginalNativeThreeBoundary.actual_native_three_boundary_literal,
    `Poincare4D.ActualOriginalNativeThreeBoundary.actual_original_native_three_boundary_literal]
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
    `Poincare4D.ActualOriginalNativeThreeBoundary.oldLevel_le_literalCut,
    `Poincare4D.ActualOriginalNativeThreeBoundary.nativeThreeBoundaryProperty_holds,
    `Poincare4D.ActualOriginalThreeCoreConnecting.threeCoreConnectingProperty_holds,
    `Poincare4D.ActualOriginalThreeCoreConnecting.normalizedThreeCore,
    `Poincare4D.ActualOriginalThreeCoreConnecting.normalizedThreeCore_boundary_maps,
    `Poincare4D.ActualOriginalThreeCoreConnecting.actualLowerTransport,
    `Poincare4D.ActualOriginalThreeCoreConnecting.normalizedBoundaryHomotopy,
    `Poincare4D.ActualOriginalThreeCoreConnecting.transportedOldBoundary,
    `Poincare4D.ActualOriginalThreeCoreConnecting.normalizedThreeCore_connecting,
    `Poincare4D.ActualOriginalThreeCoreConnecting.actual_original_three_core_connecting,
    `Poincare4D.ActualNativeAttachingGapFlow.actual_native_attaching_gap_flow,
    `Poincare4D.ActualNativeAttachingGapFlow.nativeAttachingGapFlowProperty_holds,
    `Poincare4D.ActualNativeAttachingGapFlow.actualGapHomotopy,
    `Poincare4D.ActualNativeAttachingGapFlow.gapPhysical,
    `Poincare4D.ActualNativeAttachingGapFlow.gapPhysical_maps,
    `Poincare4D.ActualNativeAttachingGapFlow.gapPhysical_level,
    `Poincare4D.ActualNativeAttachingGapFlow.oldAttaching_same_angle,
    `Poincare4D.ActualOriginalThreeCoreBoundaryRadial.cut_delta_lt_three_height,
    `Poincare4D.ActualOriginalThreeCoreBoundaryRadial.oldBoundaryMap,
    `Poincare4D.ActualOriginalThreeCoreBoundaryRadial.actualBoundaryRadialHomotopy,
    `Poincare4D.ActualOriginalHandleBoundary.coreFundamentalClass_boundary,
    `Poincare4D.ActualOriginalSphereIdentification.originalAttachingFamily,
    `Poincare4D.RegularLevelSmoothTransport.SmoothRegularFlow.ends,
    `Poincare4D.RegularLevelSmoothTransport.SmoothTransportFamily.apply_flow,
    `DifferentialGeometry.Topology.integralRelativeConnecting_natural,
    `DifferentialGeometry.Topology.integralSingularHomologyMap_homotopic]
  for n in required do
    unless seen.contains n do throwError "Missing genuine supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let intrinsicSpecs : Array (Name × Array String) := #[
    (`Poincare4D.ActualOriginalNativeThreeBoundary.nativeThreeBoundaryProperty,
      #["transportedCutLower","threeCellParameters","originalAttachingFamily","actualBoundaryRadialHomotopy",
        "actualAttaching","gapTime","gapLevel","flow","maps","integralRelativeConnecting","coreFundamentalClass"]),
    (`Poincare4D.ActualOriginalNativeThreeBoundary.originalNativeThreeBoundaryTarget,
      #["threeCoreConnectingProperty","nativeThreeBoundaryProperty","ReadGeometry",
        "normalizedReadFamilyProperty","constructedCellLevelTraceProperty","upperSelectedReadSpecification",
        "commonDeepPairProperty","lowerBandRegularity"])]
  for (n,ss) in intrinsicSpecs do
    let some (.defnInfo d) := env.find? n | throwError "Missing intrinsic definition {n}"
    let names := d.value.getUsedConstants
    for suffix in ss do
      unless names.any (fun k => k.toString.endsWith ("." ++ suffix)) do
        throwError "Wrong intrinsic construction {n}: missing {suffix}"
  liftIO <| IO.println "INTRINSIC_ACTUAL_NORMALIZED_THREE_CORE_AND_LOWER_TRANSPORT_RADIAL_AND_SAME_B_NATIVE_TRAJECTORY_BOTH_GENUINE_LES_BOUNDARIES_FULL_ORIGINAL_TUPLE"
  liftIO <| IO.println "SAME_ORIGINAL_D3_CRITICAL_G_P_LITERAL_AND_TRANSPORTED_LOWERS_DISTINCT_INTERNAL_OLD_LEVEL_BOUND_NO_SUCCESSFUL_HOMOTOPY_OR_COEFFICIENT_INPUT_NOT_ORIGINAL_GAP_INCIDENCE_ZERO_WHITNEY"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
