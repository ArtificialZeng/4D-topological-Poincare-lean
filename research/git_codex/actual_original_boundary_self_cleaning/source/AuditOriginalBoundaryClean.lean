import OriginalBoundaryCleanForget
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalBoundarySelfCleaningGate
open Poincare4D.ActualOriginalBoundarySelfCleaning
theorem gate_actual_original_inputs : originalBoundaryCleanCapPairTarget :=
  originalBoundaryCleanCapPairTarget_holds
example : originalBoundaryCleanCapReadyTarget := originalBoundaryCleanCapReadyTarget_holds
example := originalBoundaryCleanCapReady_forget
example := originalBoundaryCleanCapPair_forget
end Poincare4D.ActualOriginalBoundarySelfCleaningGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalBoundaryCleanTarget, `OriginalProtectedSource,
    `FixedBoundaryCapData, `MixedGermTransport, `FixedBoundaryEnrichment,
    `OriginalBoundaryCleanupCore, `OriginalBoundaryCleanCapCore, `OriginalBoundaryCleanMain,
    `OriginalBoundaryCleanForget, `AuditOriginalBoundaryClean]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalBoundaryClean
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted declaration {n}"
      count := count+1
      if isPrivateName n then privateCount := privateCount+1
      if n.isInternalDetail then generated := generated+1
      moduleCounts := moduleCounts.insert m (moduleCounts.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if moduleCounts.getD m 0 == 0 then throwError "Missing owned module {m}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalBoundarySelfCleaning.originalBoundaryCleanCapPairTarget_holds]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe in transitive closure: {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualOriginalInteriorSelfPlumbing.originalInteriorSelfCapPairTarget_holds,
    `Poincare4D.ActualOriginalBoundarySelfCleaning.protected_source_injective,
    `Poincare4D.ActualControlledBoundarySelfCleaning.controlledBoundary_with_consequences,
    `Poincare4D.ActualControlledBoundarySelfCleaning.controlled_forbidden_incidence,
    `Poincare4D.ActualControlledBoundarySelfCleaning.controlled_forbidden_germ,
    `Poincare4D.ActualOriginalBoundarySelfCleaning.native_derivative_of_germ,
    `Poincare4D.ActualOriginalBoundarySelfCleaning.plane_mixed_of_germs,
    `Poincare4D.ActualOriginalBoundarySelfCleaning.sphere_mixed_of_germs,
    `Poincare4D.ActualOriginalFixedSphereMixedTriples.exactRadiusSphereTarget_holds,
    `Poincare4D.ActualOriginalMixedTransversality.originalMixedTransportTarget_holds,
    `Poincare4D.ActualOriginalBoundarySelfCleaning.cleanup_fixed_base,
    `Poincare4D.ActualOriginalBoundarySelfCleaning.enrich_fixed_boundary_cap,
    `Poincare4D.ActualOriginalBoundarySelfCleaning.boundary_clean_pair_interior,
    `Poincare4D.ActualOriginalIsolatedMixedPlumbing.mixed_source_unique,
    `Poincare4D.ActualOriginalIsolatedMixedPlumbing.mixed_source_interiors,
    `Poincare4D.ActualOriginalIsolatedMixedPlumbing.isolatedMixedPlumbingTarget_holds,
    `Poincare4D.ActualOriginalFiniteMixedPlumbing.finiteMixedPlumbingTarget_holds,
    `Poincare4D.ActualOriginalClosedMixedPairs.finiteMixedPairRecognitionTarget_holds,
    `Poincare4D.ActualOriginalInteriorSelfPlumbing.interiorSelfPlumbingTarget_holds,
    `Poincare4D.ActualOriginalBoundarySelfCleaning.originalBoundaryCleanCapReady_of_interior]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalBoundarySelfCleaning.originalBoundaryCleanCapReadyTarget_holds,
        `Poincare4D.ActualOriginalBoundarySelfCleaning.originalBoundaryCleanCapReadyTarget),
      (`Poincare4D.ActualOriginalBoundarySelfCleaning.originalBoundaryCleanCapPairTarget_holds,
        `Poincare4D.ActualOriginalBoundarySelfCleaning.originalBoundaryCleanCapPairTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
