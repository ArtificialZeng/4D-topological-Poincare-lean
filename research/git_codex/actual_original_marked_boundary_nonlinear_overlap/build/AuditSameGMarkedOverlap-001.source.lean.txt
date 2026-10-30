import SameGMarkedOverlapMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlapGate
open ActualOriginalMarkedBoundaryNonlinearOverlap
theorem actual_full_map_overlap : sameGMarkedOverlapTarget := sameGMarkedOverlapTarget_holds
end Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlapGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`SameGInjectiveLocalChart,`SameGMarkedOverlapTarget,`SameGBoundaryTubeChartCore,`SameGMarkedOverlapRoomCore,`SameGMarkedOverlapMain,`AuditSameGMarkedOverlap]
  let mut count := 0
  let mut gen := 0
  let mut priv := 0
  for (n,ci) in env.constants.toList do
    let module := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditSameGMarkedOverlap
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.sameGMarkedOverlapTarget_holds]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure {n}"
      if ci.isUnsafe then throwError "Unsafe actual closure {n}"
      let values : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in values.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  for n in #[`Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.sameGBoundaryChart,
    `Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.marked_cap_circle_injective,
    `Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.sameGDiskFamily,
    `Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.sameGMarkedOverlapRoom,
    `Poincare4D.ActualOriginalResidualNormalTubes.sameFamilySubcoreTubeTarget_holds,
    `DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_of_injOn,
    `Poincare4D.ActualOriginalMarkedBoundaryPlacement.markedBoundaryPlacementTarget_holds,
    `Poincare4D.ActualMarkedBoundaryRefinement.restrictMarkedBoundarySolidTorus,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.markedBoundaryShift,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.MarkedBoundarySolidTorus.zero,
    `Poincare4D.ActualOriginalResidualNormalTubes.SubcoreTube.zero,
    `Poincare4D.ActualOriginalMarkedBoundaryIsolation.MarkedBoundaryRefinement.whole_cap_recognition] do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  let some ci := env.find? `Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.sameGMarkedOverlapTarget_holds | throwError "Missing actual placement producer"
  unless ci.type == mkConst `Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.sameGMarkedOverlapTarget do
    throwError "Changed frozen placement raw type"
  liftIO <| IO.println "SUPPLIED sameGMarkedOverlapTarget"
  liftIO <| IO.println "ORIGINAL_NORMALIZED_G_CONSUMER_NOT_SUPPLIED_BY_THIS_GENERIC_CHECKPOINT"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}; GENERIC_SAME_G_FULL_NONLINEAR_MAP"
