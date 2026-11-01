import OriginalTorusLongitudeMain
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalTorusLongitudeGate
theorem actual_original_raw : Poincare4D.ActualOriginalMarkedTorusLongitude.originalMarkedTorusLongitudeTarget :=
  Poincare4D.ActualOriginalMarkedTorusLongitude.actual_original_marked_torus_longitude
end Poincare4D.ActualOriginalTorusLongitudeGate
#print axioms Poincare4D.ActualOriginalTorusLongitudeGate.actual_original_raw

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`OriginalTorusLongitudeTarget,`OriginalTorusLongitudeCore,
    `OriginalTorusLongitudeMain,`AuditOriginalTorusLongitude]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (name,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditOriginalTorusLongitude
    if owned.contains m then
      let axs ← collectAxioms name
      unless axs.all allowed.contains do throwError "Nonstandard axioms {name}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Unsafe/unproved/partial/implemented owned declaration {name}"
      count := count+1
      if isPrivateName name then priv := priv+1
      if name.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {name} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  let old := `Poincare4D.ManifoldRelativeCompletion.mem_nativeInteriorChart_source
  let current := `Poincare4D.ActualNativeInteriorPair.nativeInteriorPoint
  let some oi := env.getModuleIdxFor? old | throwError "Missing exact existing completion chart"
  let some ni := env.getModuleIdxFor? current | throwError "Current native chart lost"
  unless env.header.moduleNames[oi.toNat]! == `CapPairingCompletionCharts do
    throwError "Unexpected completion chart provider"
  unless env.header.moduleNames[ni.toNat]! == `NativeInteriorCharts do
    throwError "Current native chart provider was replaced"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[
    `Poincare4D.ActualOriginalMarkedTorusLongitude.actual_original_marked_torus_longitude,
    `Poincare4D.ActualOriginalMarkedTorusLongitude.original_torus_longitude_literal]
  while !stack.isEmpty do
    let name := stack.back!
    stack := stack.pop
    unless seen.contains name do
      seen := seen.insert name
      let some ci := env.find? name | throwError "Unknown closure constant {name}"
      if ci.isUnsafe then throwError "Unsafe closure constant {name}"
      let values : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in values.push ci.type do
        for c in e.getUsedConstants do
          unless seen.contains c do stack := stack.push c
  let required : Array Name := #[
    `Poincare4D.ActualOriginalMarkedTorusLongitude.original_beta_false,
    `Poincare4D.ActualOriginalMarkedTorusLongitude.original_beta_true,
    `Poincare4D.ActualOriginalMarkedTorusLongitude.original_beta_angular_sign,
    `Poincare4D.ActualOriginalMarkedTorusLongitude.angular_line_hasFDerivAt,
    `Poincare4D.ActualOriginalMarkedTorusLongitude.angular_curve_native,
    `Poincare4D.ActualOriginalMarkedTorusLongitude.original_angular_column,
    `Poincare4D.ActualOriginalMarkedTorusLongitude.originalMarkedTorusLongitudeTarget_holds,
    `Poincare4D.ActualOriginalMarkedTorusLongitude.originalTorusAngularCurve,
    `Poincare4D.ActualOriginalMarkedTorusLongitude.originalTorusAngularSign,
    `Poincare4D.ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus,
    `Poincare4D.ActualCassonMarkedNullityNextSpec.unit_mem_annulus,
    `Poincare4D.ActualTruncatedThirdCoreIncidence.betaPt,
    `Poincare4D.ActualThirdCoreTrack.crossingAngles,
    `Poincare4D.ThreeStageMeridian.facePuncture,
    `Poincare4D.ThreeStageSmoothAtlas.Incoming.ieMarkedChart,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.markedColumn,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.MarkedBoundaryFrame.sigma_value,
    `Poincare4D.ActualDoublePointNormalForm.transport_apply,
    `mfderiv_comp]
  for name in required do
    unless (env.find? name).isSome do throwError "Misnamed actual supplier {name}"
    unless seen.contains name do throwError "Missing actual supplier {name}"
    liftIO <| IO.println s!"USES {name}"
  let pairs : Array (Name × Name) := #[
    (`Poincare4D.ActualOriginalMarkedTorusLongitude.actual_original_marked_torus_longitude,
     `Poincare4D.ActualOriginalMarkedTorusLongitude.originalMarkedTorusLongitudeTarget)]
  for (producer,target) in pairs do
    let some ci := env.find? producer | throwError "Missing producer {producer}"
    unless ci.type == mkConst target do throwError "Changed frozen exact target type {producer}"
    liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  let some expanded := env.find? `Poincare4D.ActualOriginalMarkedTorusLongitude.original_torus_longitude_literal
    | throwError "Missing expanded SAME chosen-L contract"
  unless (← liftTermElabM <| Meta.isDefEq expanded.type
      (mkConst `Poincare4D.ActualOriginalMarkedTorusLongitude.originalMarkedTorusLongitudeTarget)) do
    throwError "Expanded actual chosen-L output differs from frozen raw"
  liftIO <| IO.println "EXPANDED_ORIGINAL_T_HT_W_SAME_IEMARKEDCHART_BETAPT_CAP_M_ACTUAL_SIGN_AND_QUOTIENT"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {pairs.size} STD3 {allowed}"
