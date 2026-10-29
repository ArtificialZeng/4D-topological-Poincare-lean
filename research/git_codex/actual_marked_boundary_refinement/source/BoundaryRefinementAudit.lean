import BoundaryRefinementMain
import Lean

set_option autoImplicit false
namespace Poincare4D.ActualMarkedBoundaryRefinementGate
theorem refinement_only : ActualOriginalMarkedBoundaryIsolation.markedBoundaryRefinementTarget :=
  ActualMarkedBoundaryRefinement.markedBoundaryRefinementTarget_holds
end Poincare4D.ActualMarkedBoundaryRefinementGate
#print axioms Poincare4D.ActualMarkedBoundaryRefinementGate.refinement_only

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`BoundaryRefinementCore,`BoundaryRefinementMain,`BoundaryRefinementAudit]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `BoundaryRefinementAudit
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
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualMarkedBoundaryRefinement.markedBoundaryRefinementTarget_holds]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown proof-closure declaration {n}"
      if ci.isUnsafe then throwError "Unsafe actual closure declaration {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  for n in #[`Poincare4D.ActualOriginalMarkedBoundaryIsolation.markedBoundaryActualAvoidanceRoom,
    `Poincare4D.ActualOriginalMarkedBoundaryIsolation.boundaryObstacleTarget_holds,
    `Poincare4D.ActualOriginalMarkedBoundaryIsolation.actualBoundaryObstacle,
    `Poincare4D.ActualMarkedBoundaryRefinement.restrictMarkedBoundarySolidTorus,
    `Poincare4D.ActualMarkedBoundaryRefinement.cap_eq_forces_zero_of_avoids,
    `Poincare4D.ActualMarkedBoundaryRefinement.closed_parameters_mem_room,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.MarkedBoundarySolidTorus.source_valid,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.MarkedBoundarySolidTorus.smooth,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.MarkedBoundarySolidTorus.local_diffeomorphism,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.MarkedBoundarySolidTorus.open_embedding,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.MarkedBoundarySolidTorus.zero,
    `PartialEquiv.injOn,`Topology.IsOpenEmbedding.of_comp,`Continuous.isClosedEmbedding,
    `isCompact_range,`IsCompact.exists_thickening_subset_open,`Metric.thickening_mono] do
    unless seen.contains n do throwError "Actual supplier absent from proof closure {n}"
    liftIO <| IO.println s!"USES {n}"
  let main := `Poincare4D.ActualMarkedBoundaryRefinement.markedBoundaryRefinementTarget_holds
  let target := `Poincare4D.ActualOriginalMarkedBoundaryIsolation.markedBoundaryRefinementTarget
  let some ci := env.find? main | throwError "Missing refinement factory"
  unless ci.type == mkConst target do throwError "Frozen strict refinement target type changed"
  if env.header.moduleNames.contains `OriginalCompletionNativeInteriorChartsCompat then
    throwError "Rejected native interior alias imported"
  liftIO <| IO.println "NO_REJECTED_NATIVE_INTERIOR_ALIAS"
  liftIO <| IO.println s!"SUPPLIED {main} {target}"
  liftIO <| IO.println "SCOPE strict child of SAME stored marking, whole-product obstacle avoidance and whole-cap zero-axis recognition; no original consumer or framing claim"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
