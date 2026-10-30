import OriginalUnitWholeCutConsumer
import AuditActualUnitWholeCut
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalUnitWholeCutGate
open ActualOriginalFiniteSourceFootNormalization ActualOriginalUnitWholeCutAssembly
theorem original_only : originalUnitWholeCutPairTarget := originalUnitWholeCutPairTarget_holds
theorem preserve_same_witness : originalUnitWholeCutForgetTarget := originalUnitWholeCutForgetTarget_holds
end Poincare4D.ActualOriginalUnitWholeCutGate
#print axioms Poincare4D.ActualOriginalUnitWholeCutGate.original_only

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalUnitWholeCutTarget, `OriginalUnitWholeCutCore, `OriginalUnitWholeCutMain, `OriginalUnitWholeCutConsumer, `AuditOriginalUnitWholeCut]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalUnitWholeCut
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      moduleCounts := moduleCounts.insert m (moduleCounts.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if moduleCounts.getD m 0 == 0 then throwError "Missing owned module {m}"
  if env.header.moduleNames.contains `OriginalCompletionNativeInteriorChartsCompat then
    throwError "Rejected wholesale NativeInterior alias imported"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalFiniteSourceFootNormalization.originalUnitWholeCutPairTarget_holds, `Poincare4D.ActualOriginalFiniteSourceFootNormalization.originalUnitWholeCutForgetTarget_holds, `Poincare4D.ActualOriginalFiniteSourceFootNormalization.originalUnitWholeCutPairForgetTarget_holds]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe closure constant {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[`Poincare4D.ActualFinitePlanarClosedDiskMotion.finitePlanarClosedDiskTarget_holds,
    `Poincare4D.ActualOriginalFiniteSourceFootNormalization.actualSourceFootNormalization_of_planar,
    `Poincare4D.ActualOriginalFiniteSourceFootNormalization.actualSourceFootNormalizationTarget_holds,
    `Poincare4D.ActualOriginalFiniteSourceFootNormalization.commonReflectedRadialTarget_holds,
    `Poincare4D.ActualOriginalFiniteSourceFootNormalization.unitWholeCut_of_sourceFoot,
    `Poincare4D.ActualOriginalFiniteSourceFootNormalization.unitWholeCutTarget_holds,
    `Poincare4D.ActualOriginalFiniteSourceFootNormalization.unitWholeCutInsideOpen_of_whole,
    `Poincare4D.ActualWholeFiniteCutComparison.transportedWholeFiniteCutTarget_holds,
    `Poincare4D.ActualRealizedCutCallerConfinement.fixed_compatible_caller_radius,
    `Poincare4D.ActualRealizedCutCallerConfinement.realized_cut_range_in_caller,
    `Poincare4D.ActualCutRadiusStrictBridge.strictCutAtRadiusTarget_holds,
    `Poincare4D.ActualOriginalFiniteSourceFootNormalization.UnitWholeCutData,
    `Poincare4D.ActualOriginalUnitWholeCutAssembly.normalizedRealizedWithUnitWholeCut_of_inside,
    `Poincare4D.ActualOriginalUnitWholeCutAssembly.normalizedRealizedWithUnitWholeCut_forget,
    `Poincare4D.ActualOriginalUnitWholeCutAssembly.originalUnitWholeCutFromReady_of_inside,
    `Poincare4D.ActualOriginalUnitWholeCutAssembly.originalUnitWholeCutPair_of_inside,
    `Poincare4D.ActualOriginalUnitWholeCutAssembly.originalUnitWholeCutForget,
    `Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.originalBoundaryNonlinearPairTarget_holds,
    `Poincare4D.ActualSupportedTwoStageSDR.SupportedTwoStageSDR.domain_open,
    `Poincare4D.ActualSupportedTwoStageSDR.SupportedTwoStageSDR.core_subset,
    `Poincare4D.ActualSupportedTwoStageSDR.SupportedTwoStageSDR.zeroFamily,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.supportedOpenUnion,
    `Exists.imp]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed required constant {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[(`Poincare4D.ActualFinitePlanarClosedDiskMotion.finitePlanarClosedDiskTarget_holds, `Poincare4D.ActualOriginalFiniteSourceFootNormalization.finitePlanarClosedDiskTarget),
    (`Poincare4D.ActualOriginalFiniteSourceFootNormalization.actualSourceFootNormalizationTarget_holds, `Poincare4D.ActualOriginalFiniteSourceFootNormalization.actualSourceFootNormalizationTarget),
    (`Poincare4D.ActualOriginalFiniteSourceFootNormalization.commonReflectedRadialTarget_holds, `Poincare4D.ActualOriginalFiniteSourceFootNormalization.commonReflectedRadialTarget),
    (`Poincare4D.ActualOriginalFiniteSourceFootNormalization.unitWholeCutTarget_holds, `Poincare4D.ActualOriginalFiniteSourceFootNormalization.unitWholeCutTarget),
    (`Poincare4D.ActualOriginalFiniteSourceFootNormalization.unitWholeCutInsideOpenTarget_holds, `Poincare4D.ActualOriginalFiniteSourceFootNormalization.unitWholeCutInsideOpenTarget),
    (`Poincare4D.ActualOriginalFiniteSourceFootNormalization.originalUnitWholeCutFromReadyTarget_holds, `Poincare4D.ActualOriginalUnitWholeCutAssembly.originalUnitWholeCutFromReadyTarget),
    (`Poincare4D.ActualOriginalFiniteSourceFootNormalization.originalUnitWholeCutPairTarget_holds, `Poincare4D.ActualOriginalUnitWholeCutAssembly.originalUnitWholeCutPairTarget),
    (`Poincare4D.ActualOriginalFiniteSourceFootNormalization.originalUnitWholeCutForgetTarget_holds, `Poincare4D.ActualOriginalUnitWholeCutAssembly.originalUnitWholeCutForgetTarget),
    (`Poincare4D.ActualOriginalFiniteSourceFootNormalization.originalUnitWholeCutPairForgetTarget_holds, `Poincare4D.ActualOriginalUnitWholeCutAssembly.originalUnitWholeCutPairForgetTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Changed exact frozen raw type {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
