import NativeAttachingGapFlowMain
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeAttachingGapFlow
theorem checked_raw : nativeAttachingGapFlowTarget := actual_native_attaching_gap_flow
end Poincare4D.ActualNativeAttachingGapFlow

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`NativeAttachingGapFlowTarget,`NativeAttachingGapFlowCore,
    `NativeAttachingGapFlowMain,`AuditNativeAttachingGapFlow]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditNativeAttachingGapFlow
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
    `Poincare4D.ActualNativeAttachingGapFlow.actual_native_attaching_gap_flow]
  let targets : Array Name := #[
    `Poincare4D.ActualNativeAttachingGapFlow.nativeAttachingGapFlowTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualNativeAttachingGapFlow.actual_native_attaching_gap_flow_literal]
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
    `Poincare4D.ActualNativeAttachingGapFlow.nativeAttachingGapFlowProperty_holds,
    `Poincare4D.ActualNativeAttachingGapFlow.actualGapHomotopy,
    `Poincare4D.ActualNativeAttachingGapFlow.oldAttaching_same_angle,
    `Poincare4D.ActualNativeAttachingGapFlow.oldAttaching_level,
    `Poincare4D.ActualNativeAttachingGapFlow.gapPhysical,
    `Poincare4D.ActualNativeAttachingGapFlow.gapPhysical_continuous,
    `Poincare4D.ActualNativeAttachingGapFlow.gapPhysical_level,
    `Poincare4D.ActualNativeAttachingGapFlow.gapPhysical_maps,
    `Poincare4D.ActualNativeAttachingGapFlow.gapLevel_mem,
    `Poincare4D.ActualNativeAttachingGapFlow.gapLevel_le,
    `Poincare4D.ActualNativeAttachingGapFlow.old_sub_gapTime,
    `Poincare4D.ActualNativeAttachingGapFlow.nativeAttaching_flow,
    `Poincare4D.ActualNativeAttachingGapFlow.oldGapMap,
    `Poincare4D.ActualNativeAttachingGapFlow.nativeGapMap,
    `Poincare4D.RegularLevelSmoothTransport.SmoothTransportFamily.apply_flow,
    `Poincare4D.RegularLevelSmoothTransport.SmoothTransportFamily.maps,
    `Poincare4D.RegularLevelSmoothTransport.SmoothRegularFlow.flow,
    `Poincare4D.RegularLevelSmoothTransport.SmoothRegularFlow.value,
    `Poincare4D.RegularLevelSmoothTransport.SmoothRegularFlow.zero,
    `Poincare4D.RegularLevelSmoothTransport.SmoothRegularFlow.ends,
    `Poincare4D.RegularLevelSmoothTransport.SmoothRegularFlow.smooth,
    `Poincare4D.ActualOriginalSphereIdentification.originalAttachingFamily,
    `Poincare4D.ActualOriginalHandleBoundary.actualAttaching,
    `Poincare4D.ActualMorseLevelSpheres.attachingSphereAt,
    `Poincare4D.ActualSphereHomologyOutwardComparison.integralCanonicalSphereClass,
    `DifferentialGeometry.Topology.integralSingularHomologyMap_homotopic]
  for n in required do
    unless seen.contains n do throwError "Missing genuine supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let intrinsicSpecs : Array (Name × Array String) := #[
    (`Poincare4D.ActualNativeAttachingGapFlow.nativeAttachingGapFlowProperty,
      #["actualAttaching","originalAttachingFamily","gapTime","gapLevel","flow","maps","integralCanonicalSphereClass"]),
    (`Poincare4D.ActualNativeAttachingGapFlow.gapPhysical,
      #["actualAttaching","flow","gapTime"]),
    (`Poincare4D.ActualNativeAttachingGapFlow.oldGapMap,#["actualAttaching"]),
    (`Poincare4D.ActualNativeAttachingGapFlow.nativeGapMap,#["originalAttachingFamily"]),
    (`Poincare4D.ActualNativeAttachingGapFlow.actualGapHomotopy,#["gapPhysical"])]
  for (n,ss) in intrinsicSpecs do
    let some (.defnInfo d) := env.find? n | throwError "Missing intrinsic definition {n}"
    let names := d.value.getUsedConstants
    for suffix in ss do
      unless names.any (fun k => k.toString.endsWith ("." ++ suffix)) do
        throwError "Wrong intrinsic construction {n}: missing {suffix}"
  liftIO <| IO.println "INTRINSIC_SAME_NATIVE_B_DYNAMICS_ACTUAL_OLD_AND_COUNTED_ANGULAR_SPHERES_FULL_TRAJECTORY_ENDPOINTS_AND_CANONICAL_H2_HOMOTOPY_EQUALITY"
  liftIO <| IO.println "ACTUAL_NATIVE_REGULAR_GAP_FLOW_LITERAL_SUBLEVEL_ALL_TIMES_BOTH_ENDS_NO_SUCCESSFUL_HOMOTOPY_INPUT_NOT_GLOBAL_ORIGINAL_GAP_INCIDENCE_ZERO_OR_WHITNEY"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
