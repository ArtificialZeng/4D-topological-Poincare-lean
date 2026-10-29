import OriginalBoundaryIsolationConsumer
import BoundaryRefinementAudit
import OriginalBoundaryIsolationAudit
import AuditBoundaryObstacleLeaf
import AuditBoundaryAvoidanceRoom
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMarkedBoundaryIsolationFullGate
open ActualOriginalMarkedBoundaryIsolation ActualOriginalBoundaryIsolationAssembly
theorem original_only : originalBoundaryIsolationPairTarget := originalBoundaryIsolationPairTarget_holds
theorem preserve_same_witness : originalBoundaryIsolationForgetTarget := originalBoundaryIsolationForgetTarget_holds
end Poincare4D.ActualOriginalMarkedBoundaryIsolationFullGate
#print axioms Poincare4D.ActualOriginalMarkedBoundaryIsolationFullGate.original_only

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`MarkedBoundaryIsolationTarget, `BoundaryObstacleCore, `AuditBoundaryObstacleLeaf, `MarkedBoundaryAvoidanceRoomCore, `AuditBoundaryAvoidanceRoom, `OriginalBoundaryIsolationConsumer, `AuditOriginalBoundaryIsolation, `BoundaryRefinementCore, `BoundaryRefinementMain, `BoundaryRefinementAudit, `OriginalBoundaryIsolationTarget, `OriginalBoundaryIsolationCore, `OriginalBoundaryIsolationMain, `OriginalBoundaryIsolationAudit]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalBoundaryIsolation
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalMarkedBoundaryIsolation.originalBoundaryIsolationPairTarget_holds, `Poincare4D.ActualOriginalMarkedBoundaryIsolation.originalBoundaryIsolationPairForgetTarget_holds, `Poincare4D.ActualOriginalMarkedBoundaryIsolation.originalBoundaryIsolationForgetTarget_holds]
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
  let required : Array Name := #[`Poincare4D.ActualOriginalMarkedBoundaryIsolation.boundaryObstacleTarget_holds,
    `Poincare4D.ActualOriginalMarkedBoundaryIsolation.markedBoundaryActualAvoidanceRoom,
    `Poincare4D.ActualMarkedBoundaryRefinement.markedBoundaryRefinementTarget_holds,
    `Poincare4D.ActualMarkedBoundaryRefinement.restrictMarkedBoundarySolidTorus,
    `Poincare4D.ActualMarkedBoundaryRefinement.cap_eq_forces_zero_of_avoids,
    `Poincare4D.ActualOriginalBoundaryIsolationAssembly.refinementAtCut,
    `Poincare4D.ActualOriginalBoundaryIsolationAssembly.andMapKeepingLeft,
    `Poincare4D.ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationFromReady_of_refinement,
    `Poincare4D.ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationPair_of_refinement,
    `Poincare4D.ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationForget,
    `Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusPairTarget_holds,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.MarkedBoundarySolidTorus.zero,
    `Poincare4D.ActualOriginalBoundarySelfCleaning.BoundarySelfClean,
    `PartialEquiv.injOn,
    `IsCompact.diff,
    `IsCompact.image_of_continuousOn,
    `Exists.imp]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed required constant {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[(`Poincare4D.ActualOriginalMarkedBoundaryIsolation.boundaryObstacleTarget_holds, `Poincare4D.ActualOriginalMarkedBoundaryIsolation.boundaryObstacleTarget),
    (`Poincare4D.ActualMarkedBoundaryRefinement.markedBoundaryRefinementTarget_holds, `Poincare4D.ActualOriginalMarkedBoundaryIsolation.markedBoundaryRefinementTarget),
    (`Poincare4D.ActualOriginalMarkedBoundaryIsolation.originalBoundaryIsolationFromReadyTarget_holds, `Poincare4D.ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationFromReadyTarget),
    (`Poincare4D.ActualOriginalMarkedBoundaryIsolation.originalBoundaryIsolationPairTarget_holds, `Poincare4D.ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationPairTarget),
    (`Poincare4D.ActualOriginalMarkedBoundaryIsolation.originalBoundaryIsolationForgetTarget_holds, `Poincare4D.ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationForgetTarget),
    (`Poincare4D.ActualOriginalMarkedBoundaryIsolation.originalBoundaryIsolationPairForgetTarget_holds, `Poincare4D.ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationPairForgetTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Changed exact frozen raw type {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
