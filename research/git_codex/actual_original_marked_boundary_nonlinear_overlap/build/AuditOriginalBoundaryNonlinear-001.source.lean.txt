import OriginalBoundaryNonlinearConsumer
import AuditSameGMarkedOverlap
import OriginalBoundaryNonlinearAudit
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlapFullGate
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualOriginalBoundaryNonlinearAssembly
theorem original_only : originalBoundaryNonlinearPairTarget := originalBoundaryNonlinearPairTarget_holds
theorem preserve_same_witness : originalBoundaryNonlinearForgetTarget := originalBoundaryNonlinearForgetTarget_holds
end Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlapFullGate
#print axioms Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlapFullGate.original_only

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SameGInjectiveLocalChart, `SameGMarkedOverlapTarget, `SameGBoundaryTubeChartCore, `SameGMarkedOverlapRoomCore, `SameGMarkedOverlapMain, `AuditSameGMarkedOverlap, `OriginalBoundaryNonlinearConsumer, `AuditOriginalBoundaryNonlinear, `OriginalBoundaryNonlinearTarget, `OriginalBoundaryNonlinearCore, `OriginalBoundaryNonlinearMain, `OriginalBoundaryNonlinearAudit]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalBoundaryNonlinear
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.originalBoundaryNonlinearPairTarget_holds, `Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.originalBoundaryNonlinearPairForgetTarget_holds, `Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.originalBoundaryNonlinearForgetTarget_holds]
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
  let required : Array Name := #[`Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.sameGMarkedOverlapTarget_holds,
    `Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.sameGBoundaryChart,
    `Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.sameGDiskFamily,
    `Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.sameGMarkedOverlapRoom,
    `Poincare4D.ActualOriginalResidualNormalTubes.sameFamilySubcoreTubeTarget_holds,
    `DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_of_injOn,
    `Poincare4D.ActualOriginalBoundaryNonlinearAssembly.normalizedRealizedWithNonlinearOverlap_of_overlap,
    `Poincare4D.ActualOriginalBoundaryNonlinearAssembly.normalizedRealizedWithNonlinearOverlap_forget,
    `Poincare4D.ActualOriginalBoundaryNonlinearAssembly.originalBoundaryNonlinearFromReady_of_overlap,
    `Poincare4D.ActualOriginalBoundaryNonlinearAssembly.originalBoundaryNonlinearPair_of_overlap,
    `Poincare4D.ActualOriginalBoundaryNonlinearAssembly.originalBoundaryNonlinearForget,
    `Poincare4D.ActualOriginalMarkedBoundaryPlacement.originalBoundaryPlacementPairTarget_holds,
    `Poincare4D.ActualOriginalBoundaryPlacementAssembly.capCircle_subset_of_core,
    `Poincare4D.ActualSupportedTwoStageSDR.SupportedTwoStageSDR.domain_open,
    `Poincare4D.ActualSupportedTwoStageSDR.SupportedTwoStageSDR.core_subset,
    `Poincare4D.ActualSupportedTwoStageSDR.SupportedTwoStageSDR.zeroFamily,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.supportedOpenUnion,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.markedBoundaryShift,
    `Exists.imp]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed required constant {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[(`Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.sameGMarkedOverlapTarget_holds, `Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.sameGMarkedOverlapTarget),
    (`Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.originalBoundaryNonlinearFromReadyTarget_holds, `Poincare4D.ActualOriginalBoundaryNonlinearAssembly.originalBoundaryNonlinearFromReadyTarget),
    (`Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.originalBoundaryNonlinearPairTarget_holds, `Poincare4D.ActualOriginalBoundaryNonlinearAssembly.originalBoundaryNonlinearPairTarget),
    (`Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.originalBoundaryNonlinearForgetTarget_holds, `Poincare4D.ActualOriginalBoundaryNonlinearAssembly.originalBoundaryNonlinearForgetTarget),
    (`Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.originalBoundaryNonlinearPairForgetTarget_holds, `Poincare4D.ActualOriginalBoundaryNonlinearAssembly.originalBoundaryNonlinearPairForgetTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Changed exact frozen raw type {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
