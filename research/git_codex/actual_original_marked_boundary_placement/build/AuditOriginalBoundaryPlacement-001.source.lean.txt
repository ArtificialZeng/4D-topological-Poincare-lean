import OriginalBoundaryPlacementConsumer
import AuditMarkedBoundaryPlacement
import OriginalBoundaryPlacementAudit
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMarkedBoundaryPlacementFullGate
open ActualOriginalMarkedBoundaryPlacement ActualOriginalBoundaryPlacementAssembly
theorem original_only : originalBoundaryPlacementPairTarget := originalBoundaryPlacementPairTarget_holds
theorem preserve_same_witness : originalBoundaryPlacementForgetTarget := originalBoundaryPlacementForgetTarget_holds
end Poincare4D.ActualOriginalMarkedBoundaryPlacementFullGate
#print axioms Poincare4D.ActualOriginalMarkedBoundaryPlacementFullGate.original_only

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`MarkedBoundaryPlacementTarget, `MarkedOpenCarrierRoomCore, `MarkedBoundaryPlacementMain, `AuditMarkedBoundaryPlacement, `OriginalBoundaryPlacementConsumer, `AuditOriginalBoundaryPlacement, `OriginalBoundaryPlacementTarget, `OriginalBoundaryPlacementCore, `OriginalBoundaryPlacementMain, `OriginalBoundaryPlacementAudit]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalBoundaryPlacement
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalMarkedBoundaryPlacement.originalBoundaryPlacementPairTarget_holds, `Poincare4D.ActualOriginalMarkedBoundaryPlacement.originalBoundaryPlacementPairForgetTarget_holds, `Poincare4D.ActualOriginalMarkedBoundaryPlacement.originalBoundaryPlacementForgetTarget_holds]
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
  let required : Array Name := #[`Poincare4D.ActualOriginalMarkedBoundaryPlacement.markedBoundaryPlacementTarget_holds,
    `Poincare4D.ActualOriginalMarkedBoundaryPlacement.markedOpenCarrierRoom,
    `Poincare4D.ActualMarkedBoundaryRefinement.restrictMarkedBoundarySolidTorus,
    `Poincare4D.ActualOriginalBoundaryPlacementAssembly.capCircle_subset_of_core,
    `Poincare4D.ActualOriginalBoundaryPlacementAssembly.placementFromCore,
    `Poincare4D.ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementFromReady_of_placement,
    `Poincare4D.ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementPair_of_placement,
    `Poincare4D.ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementForget,
    `Poincare4D.ActualOriginalMarkedBoundaryIsolation.originalBoundaryIsolationPairTarget_holds,
    `Poincare4D.ActualSupportedTwoStageSDR.SupportedTwoStageSDR.domain_open,
    `Poincare4D.ActualSupportedTwoStageSDR.SupportedTwoStageSDR.core_subset,
    `Poincare4D.ActualSupportedTwoStageSDR.SupportedTwoStageSDR.zeroFamily,
    `Poincare4D.ActualSupportedSourceCoreControl.originalCore,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.supportedOpenUnion,
    `Exists.imp]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed required constant {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[(`Poincare4D.ActualOriginalMarkedBoundaryPlacement.markedBoundaryPlacementTarget_holds, `Poincare4D.ActualOriginalMarkedBoundaryPlacement.markedBoundaryPlacementTarget),
    (`Poincare4D.ActualOriginalMarkedBoundaryPlacement.originalBoundaryPlacementFromReadyTarget_holds, `Poincare4D.ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementFromReadyTarget),
    (`Poincare4D.ActualOriginalMarkedBoundaryPlacement.originalBoundaryPlacementPairTarget_holds, `Poincare4D.ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementPairTarget),
    (`Poincare4D.ActualOriginalMarkedBoundaryPlacement.originalBoundaryPlacementForgetTarget_holds, `Poincare4D.ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementForgetTarget),
    (`Poincare4D.ActualOriginalMarkedBoundaryPlacement.originalBoundaryPlacementPairForgetTarget_holds, `Poincare4D.ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementPairForgetTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Changed exact frozen raw type {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
