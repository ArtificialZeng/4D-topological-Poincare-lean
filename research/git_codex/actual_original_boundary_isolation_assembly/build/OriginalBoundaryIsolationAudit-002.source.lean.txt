import OriginalBoundaryIsolationMain
import Lean

set_option autoImplicit false
namespace Poincare4D.ActualOriginalBoundaryIsolationGate
theorem exact_conditional_ready : ActualOriginalMarkedBoundaryIsolation.markedBoundaryRefinementTarget →
    ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationFromReadyTarget :=
  ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationFromReady_of_refinement
theorem exact_conditional_pair : ActualOriginalMarkedBoundaryIsolation.markedBoundaryRefinementTarget →
    ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationPairTarget :=
  ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationPair_of_refinement
end Poincare4D.ActualOriginalBoundaryIsolationGate
#print axioms Poincare4D.ActualOriginalBoundaryIsolationGate.exact_conditional_pair

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`OriginalBoundaryIsolationTarget,`OriginalBoundaryIsolationCore,
    `OriginalBoundaryIsolationMain,`OriginalBoundaryIsolationAudit]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `OriginalBoundaryIsolationAudit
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
      (`Poincare4D.ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationFromReady_of_refinement,
        `Poincare4D.ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationFromReadyTarget,true),
      (`Poincare4D.ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationPair_of_refinement,
        `Poincare4D.ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationPairTarget,true),
      (`Poincare4D.ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationForget,
        `Poincare4D.ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationForgetTarget,false),
      (`Poincare4D.ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationPairForget,
        `Poincare4D.ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationPairForgetTarget,false)] do
    let some ci := env.find? producer | throwError "Missing producer {producer}"
    if conditional then
      match ci.type with
      | .forallE _ domain body _ =>
        unless domain == mkConst `Poincare4D.ActualOriginalMarkedBoundaryIsolation.markedBoundaryRefinementTarget &&
            body == mkConst target do throwError "Conditional original raw changed {producer}"
      | _ => throwError "Expected exactly one refinement hypothesis {producer}"
    else
      unless ci.type == mkConst target do throwError "Forget raw changed {producer}"
    liftIO <| IO.println s!"EXACT_RAW {producer} {target} CONDITIONAL {conditional}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[
    `Poincare4D.ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationFromReady_of_refinement,
    `Poincare4D.ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationPair_of_refinement,
    `Poincare4D.ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationForget,
    `Poincare4D.ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationPairForget]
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
    `Poincare4D.ActualOriginalBoundaryIsolationAssembly.andMapKeepingLeft,
    `Poincare4D.ActualOriginalBoundaryIsolationAssembly.refinementAtCut,
    `Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusPairTarget_holds,
    `Poincare4D.ActualOriginalMarkedBoundarySolidTorus.OriginalMarkedBoundarySolidTorusReady,
    `Poincare4D.ActualOriginalImmersionCapPair.OriginalImmersionWitness,
    `Poincare4D.ActualOriginalBoundarySelfCleaning.BoundarySelfClean,
    `Poincare4D.ActualOriginalMarkedBoundaryIsolation.markedBoundaryRefinementTarget,
    `Poincare4D.ActualOriginalMarkedBoundaryIsolation.MarkedBoundaryRefinement,
    `Poincare4D.ActualMarkedComparisonPhysicalRoom.MarkedBoundarySolidTorus,
    `ProperSpace.isCompact_closedBall,`Metric.closedBall_subset_closedBall,
    `Set.disjoint_left,`Continuous.continuousOn,`ContMDiff.continuous] do
    unless seen.contains n do throwError "Missing actual original supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "STATUS CONDITIONAL_ORIGINAL_ASSEMBLY_ONLY; GEOMETRIC_REFINEMENT_PRODUCER_NOT_SUPPLIED_HERE"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
