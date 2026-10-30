import OriginalBoundaryPlacementMain
import Lean

set_option autoImplicit false
namespace Poincare4D.ActualOriginalBoundaryPlacementGate
theorem exact_conditional_ready : ActualOriginalMarkedBoundaryPlacement.markedBoundaryPlacementTarget →
    ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementFromReadyTarget :=
  ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementFromReady_of_placement
theorem exact_conditional_pair : ActualOriginalMarkedBoundaryPlacement.markedBoundaryPlacementTarget →
    ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementPairTarget :=
  ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementPair_of_placement
end Poincare4D.ActualOriginalBoundaryPlacementGate
#print axioms Poincare4D.ActualOriginalBoundaryPlacementGate.exact_conditional_pair

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`OriginalBoundaryPlacementTarget,`OriginalBoundaryPlacementCore,
    `OriginalBoundaryPlacementMain,`OriginalBoundaryPlacementAudit]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `OriginalBoundaryPlacementAudit
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if n.isInternalDetail then gen := gen+1
      if isPrivateName n then priv := priv+1
      moduleCounts := moduleCounts.insert m (moduleCounts.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if moduleCounts.getD m 0 == 0 then throwError "Missing owned module {m}"
  for (producer,target,conditional) in #[
      (`Poincare4D.ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementFromReady_of_placement,
        `Poincare4D.ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementFromReadyTarget,true),
      (`Poincare4D.ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementPair_of_placement,
        `Poincare4D.ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementPairTarget,true),
      (`Poincare4D.ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementForget,
        `Poincare4D.ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementForgetTarget,false),
      (`Poincare4D.ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementPairForget,
        `Poincare4D.ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementPairForgetTarget,false)] do
    let some ci := env.find? producer | throwError "Missing producer {producer}"
    if conditional then
      match ci.type with
      | .forallE _ domain body _ =>
        unless domain == mkConst `Poincare4D.ActualOriginalMarkedBoundaryPlacement.markedBoundaryPlacementTarget &&
            body == mkConst target do throwError "Conditional original raw changed {producer}"
      | _ => throwError "Expected exactly one placement hypothesis {producer}"
    else
      unless ci.type == mkConst target do throwError "Forget raw changed {producer}"
    liftIO <| IO.println s!"EXACT_RAW {producer} {target} CONDITIONAL {conditional}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[
    `Poincare4D.ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementFromReady_of_placement,
    `Poincare4D.ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementPair_of_placement,
    `Poincare4D.ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementForget,
    `Poincare4D.ActualOriginalBoundaryPlacementAssembly.originalBoundaryPlacementPairForget]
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
  for n in #[
    `Poincare4D.ActualOriginalBoundaryPlacementAssembly.capCircle_subset_of_core,
    `Poincare4D.ActualOriginalBoundaryPlacementAssembly.placementFromCore,
    `Poincare4D.ActualOriginalBoundaryIsolationAssembly.andMapKeepingLeft,
    `Poincare4D.ActualOriginalMarkedBoundaryIsolation.originalBoundaryIsolationPairTarget_holds,
    `Poincare4D.ActualOriginalBoundaryIsolationAssembly.OriginalBoundaryIsolationReady,
    `Poincare4D.ActualOriginalMarkedBoundaryPlacement.markedBoundaryPlacementTarget,
    `Poincare4D.ActualOriginalMarkedBoundaryPlacement.PlacedMarkedBoundary,
    `Poincare4D.ActualSupportedTwoStageSDR.SupportedTwoStageSDR.domain_open,
    `Poincare4D.ActualSupportedTwoStageSDR.SupportedTwoStageSDR.core_subset,
    `Poincare4D.ActualSupportedTwoStageSDR.SupportedTwoStageSDR.zeroFamily,
    `Poincare4D.ActualSupportedSourceCoreControl.originalCore,
    `Metric.sphere_subset_closedBall,
    `Poincare4D.ActualSupportedOpenUnionHomotopy.supportedOpenUnion,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.MarkedBoundarySolidTorus,
    `Poincare4D.ActualOriginalMarkedBoundaryIsolation.MarkedBoundaryRefinement] do
    unless seen.contains n do throwError "Missing actual original supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "STATUS CONDITIONAL_ORIGINAL_PLACEMENT_ONLY; GENERIC_GEOMETRIC_PRODUCER_NOT_SUPPLIED_HERE"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
