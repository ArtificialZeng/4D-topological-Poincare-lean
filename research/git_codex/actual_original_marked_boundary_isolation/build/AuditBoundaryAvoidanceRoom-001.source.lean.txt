import MarkedBoundaryAvoidanceRoomCore
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMarkedBoundaryIsolationRoomGate
open ActualOriginalMarkedBoundaryIsolation
theorem compact_obstacle_only : boundaryObstacleTarget := boundaryObstacleTarget_holds
end Poincare4D.ActualOriginalMarkedBoundaryIsolationRoomGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`MarkedBoundaryIsolationTarget,`BoundaryObstacleCore,`MarkedBoundaryAvoidanceRoomCore,`AuditBoundaryAvoidanceRoom]
  let mut count := 0
  let mut gen := 0
  let mut priv := 0
  for (n,ci) in env.constants.toList do
    let module := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditBoundaryAvoidanceRoom
    if owned.contains module then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if n.isInternalDetail then gen := gen+1
      if isPrivateName n then priv := priv+1
      liftIO <| IO.println s!"AUDIT {module} {n} {axs}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalMarkedBoundaryIsolation.boundaryObstacleTarget_holds,`Poincare4D.ActualOriginalMarkedBoundaryIsolation.markedBoundaryActualAvoidanceRoom]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure {n}"
      if ci.isUnsafe then throwError "Unsafe actual closure {n}"
      let values : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in values.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  for n in #[`Poincare4D.ActualOriginalMarkedBoundaryIsolation.actualBoundaryObstacle,
    `Poincare4D.ActualOriginalBoundarySelfCleaning.BoundarySelfClean,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.markedBoundaryAnnulus,
    `IsCompact.diff,`IsCompact.image_of_continuousOn,
    `Poincare4D.ActualOriginalMarkedBoundaryIsolation.boundaryObstacleTarget_holds,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.MarkedBoundarySolidTorus.smooth,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.MarkedBoundarySolidTorus.zero] do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  let some ci := env.find? `Poincare4D.ActualOriginalMarkedBoundaryIsolation.boundaryObstacleTarget_holds | throwError "Missing compact-obstacle producer"
  unless ci.type == mkConst `Poincare4D.ActualOriginalMarkedBoundaryIsolation.boundaryObstacleTarget do
    throwError "Changed exact frozen leaf type"
  liftIO <| IO.println "SUPPLIED boundaryObstacleTarget AND actual_strict_smaller_physical_room"
  liftIO <| IO.println "UNSUPPLIED markedBoundaryRefinementTarget; ORIGINAL_CONSUMER_NOT_YET_FROZEN"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}; ACTUAL_ROOM_PARTIAL_ONLY"
