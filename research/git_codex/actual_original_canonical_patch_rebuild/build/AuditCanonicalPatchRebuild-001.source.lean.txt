import OriginalCanonicalPatchForget
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCanonicalPatchRebuildGate
open Poincare4D.ActualCanonicalPatchRebuild
theorem gate_original : originalCanonicalPatchPairTarget := originalCanonicalPatchPairTarget_holds
example : canonicalPatchRebuildTarget := canonicalPatchRebuildTarget_holds
example : originalCanonicalPatchFromReadyTarget := originalCanonicalPatchFromReadyTarget_holds
example := originalCanonicalPatchReady_forget
example := originalCanonicalPatchPair_forget
end Poincare4D.ActualCanonicalPatchRebuildGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CanonicalPatchRebuildTarget, `CanonicalRelocalizationCore, `CanonicalPatchRebuildMain, `OriginalCanonicalPatchTarget, `OriginalCanonicalPatchCore, `OriginalCanonicalPatchMain, `OriginalCanonicalPatchForget, `AuditCanonicalPatchRebuild]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditCanonicalPatchRebuild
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
  let mut stack : Array Name := #[`Poincare4D.ActualCanonicalPatchRebuild.originalCanonicalPatchPairTarget_holds, `Poincare4D.ActualCanonicalPatchRebuild.originalCanonicalPatchPair_forget]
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
    `Poincare4D.ActualCanonicalPatchRebuild.refinement_comp,
    `Poincare4D.ActualCanonicalPatchRebuild.canonical_localized_exists,
    `Poincare4D.ActualCanonicalPatchRebuild.canonicalPatchRebuildTarget_holds,
    `Poincare4D.ActualCanonicalPatchRebuild.originalCanonicalPatchFromReadyTarget_holds,
    `Poincare4D.ActualOriginalTubeWindows.produce_inner_common_collars,
    `Poincare4D.ActualOriginalOpenNeighborhood.openPlumbingNeighborhoodTarget_holds,
    `Poincare4D.ActualOriginalPatchGluing.markedPatchGluingTarget_holds,
    `Poincare4D.ActualOriginalSourceGraph.sourceImageRealizationTarget_holds,
    `Poincare4D.ActualCanonicalResidualTubes.originalCanonicalResidualPairTarget_holds,
    `Poincare4D.ActualOriginalSourceGraph.SourceImageRealization.physical_mk,
    `Poincare4D.ActualCanonicalResidualTubes.OriginalCanonicalTubePair.capNormalized,
    `Poincare4D.ActualCanonicalResidualTubes.OriginalCanonicalTubePair.opposingNormalized,
    `Poincare4D.ActualOriginalTubeWindows.WindowLocalizedResidualTubes.cap_localized,
    `Poincare4D.ActualOriginalTubeWindows.WindowLocalizedResidualTubes.opposing_localized,
    `Topology.IsOpenEmbedding.of_comp]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualCanonicalPatchRebuild.canonicalPatchRebuildTarget_holds,
        `Poincare4D.ActualCanonicalPatchRebuild.canonicalPatchRebuildTarget),
      (`Poincare4D.ActualCanonicalPatchRebuild.originalCanonicalPatchFromReadyTarget_holds,
        `Poincare4D.ActualCanonicalPatchRebuild.originalCanonicalPatchFromReadyTarget),
      (`Poincare4D.ActualCanonicalPatchRebuild.originalCanonicalPatchPairTarget_holds,
        `Poincare4D.ActualCanonicalPatchRebuild.originalCanonicalPatchPairTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
