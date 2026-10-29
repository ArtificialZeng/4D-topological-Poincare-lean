import OriginalFiniteSourceForget
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteSourceGate
open Poincare4D.ActualOriginalSourceGraph
theorem gate_actual_original_inputs : originalFiniteSourcePairTarget := originalFiniteSourcePairTarget_holds
example : originalSourceGraphTarget := originalSourceGraphTarget_holds
example : sourceImageRealizationTarget := sourceImageRealizationTarget_holds
example : originalFiniteSourceFromReadyTarget := originalFiniteSourceFromReadyTarget_holds
example := originalFiniteSourceCapReady_forget
example := originalFiniteSourceCapPair_forget
end Poincare4D.ActualOriginalFiniteSourceGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalSourceGraphTarget, `SourceImageRealizationTarget, `OriginalFiniteSourceTarget, `SourceEndpointFiberCore, `SourceImageTopologyCore, `OriginalSourceParametersCore, `ClosedSourceRealizationCore, `OriginalFiniteSourceCore, `OriginalFiniteSourceMain, `OriginalFiniteSourceForget, `AuditOriginalFiniteSource]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalFiniteSource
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
  let mut stack : Array Name := #[`Poincare4D.ActualOriginalSourceGraph.originalFiniteSourcePairTarget_holds]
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
    `Poincare4D.ActualOriginalSourceGraph.original_generators_finite,
    `Poincare4D.ActualOriginalSourceGraph.source_endpoint_value,
    `Poincare4D.ActualOriginalSourceGraph.source_endpoints_related,
    `Poincare4D.ActualOriginalSourceGraph.source_edge_value,
    `Poincare4D.ActualOriginalSourceGraph.source_generated_value,
    `Poincare4D.ActualOriginalSourceGraph.actual_two_preimages,
    `Poincare4D.ActualOriginalSourceGraph.original_cap_pair_related,
    `Poincare4D.ActualOriginalSourceGraph.original_opposing_pair_related,
    `Poincare4D.ActualOriginalSourceGraph.original_mixed_pair_related,
    `Poincare4D.ActualOriginalSourceGraph.source_value_generated,
    `Poincare4D.ActualOriginalSourceGraph.original_source_relation_iff,
    `Poincare4D.ActualOriginalSourceGraph.originalSourceGraphTarget_holds,
    `Poincare4D.ActualOriginalSourceGraph.source_eval_continuous,
    `Poincare4D.ActualOriginalSourceGraph.source_eval_mem,
    `Poincare4D.ActualOriginalSourceGraph.source_image_onto,
    `Poincare4D.ActualOriginalSourceGraph.source_sum_compact,
    `Poincare4D.ActualOriginalSourceGraph.source_quotient_compact,
    `Poincare4D.ActualOriginalSourceGraph.source_image_compact,
    `Poincare4D.ActualOriginalSourceGraph.sourceDesc,
    `Poincare4D.ActualOriginalSourceGraph.sourceDesc_continuous,
    `Poincare4D.ActualOriginalSourceGraph.sourceDesc_injective,
    `Poincare4D.ActualOriginalSourceGraph.sourceDesc_surjective,
    `Poincare4D.ActualOriginalSourceGraph.sourceImageHomeomorph,
    `Poincare4D.ActualOriginalSourceGraph.sourceImageHomeomorph_mk,
    `Poincare4D.ActualOriginalSourceGraph.family_zero_continuousOn,
    `Poincare4D.ActualOriginalSourceGraph.original_source_foot_mem,
    `Poincare4D.ActualOriginalSourceGraph.sourceAt_branch_eval,
    `Poincare4D.ActualOriginalSourceGraph.sourceInPatch,
    `Poincare4D.ActualOriginalSourceGraph.sourceInPatch_physical,
    `Poincare4D.ActualOriginalSourceGraph.sourceInPatch_mk,
    `Poincare4D.ActualOriginalSourceGraph.sourceInPatch_continuous,
    `Poincare4D.ActualOriginalSourceGraph.sourceInPatch_injective,
    `Poincare4D.ActualOriginalSourceGraph.sourceInPatch_closedEmbedding,
    `Poincare4D.ActualOriginalSourceGraph.sourceInPatch_range,
    `Poincare4D.ActualOriginalSourceGraph.source_cap_zero_agreement,
    `Poincare4D.ActualOriginalSourceGraph.source_opposing_zero_agreement,
    `Poincare4D.ActualOriginalSourceGraph.source_foot_agreement,
    `Poincare4D.ActualOriginalSourceGraph.sourceImageRealizationTarget_holds,
    `Poincare4D.ActualOriginalSourceGraph.originalFiniteSourceFromReadyTarget_holds,
    `Poincare4D.ActualOriginalSourceGraph.SourceEdge,
    `Poincare4D.ActualOriginalSourceGraph.sourceSetoid,
    `Poincare4D.ActualOriginalSourceGraph.sourceLeft,
    `Poincare4D.ActualOriginalSourceGraph.sourceRight,
    `Poincare4D.ActualOriginalSourceGraph.sourceAt,
    `Poincare4D.ActualOriginalPatchGluing.originalMarkedGluingPairTarget_holds,
    `Relation.EqvGen.setoid,
    `Continuous.quotient_lift,
    `Continuous.homeoOfEquivCompactToT2,
    `Continuous.isClosedEmbedding,
    `Quotient.compactSpace,
    `Poincare4D.ActualOriginalCutOpposingSelfPlumbing.FiniteSelfAvoidingAtlas.all_preimages,
    `Poincare4D.ActualOriginalCutOpposingSelfPlumbing.FiniteSelfAvoidingAtlas.finite_images,
    `Poincare4D.ActualOriginalFiniteMixedPlumbing.FiniteMixedPlumbingFamily.finite_pairs,
    `Poincare4D.ActualImmersionSelfPairs.doublePointImages,
    `Poincare4D.ActualOriginalResidualNormalTubes.FullDiskNormalFamily.smooth_on,
    `Poincare4D.ActualOriginalResidualNormalTubes.FullDiskNormalFamily.zero,
    `Poincare4D.ActualOriginalResidualNormalTubes.FullDiskNormalFamily.source_contains,
    `Poincare4D.ActualOriginalPatchGluing.MarkedPatchGluing.cap_zero_mark,
    `Poincare4D.ActualOriginalPatchGluing.MarkedPatchGluing.opposing_zero_mark,
    `Poincare4D.ActualOriginalPatchGluing.MarkedPatchGluing.foot_axis_mark,
    `Poincare4D.ActualOriginalOpenNeighborhood.PhysicalOpenNeighborhood.image_covered]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  for (p,t) in #[
      (`Poincare4D.ActualOriginalSourceGraph.originalSourceGraphTarget_holds,
        `Poincare4D.ActualOriginalSourceGraph.originalSourceGraphTarget),
      (`Poincare4D.ActualOriginalSourceGraph.sourceImageRealizationTarget_holds,
        `Poincare4D.ActualOriginalSourceGraph.sourceImageRealizationTarget),
      (`Poincare4D.ActualOriginalSourceGraph.originalFiniteSourceFromReadyTarget_holds,
        `Poincare4D.ActualOriginalSourceGraph.originalFiniteSourceFromReadyTarget),
      (`Poincare4D.ActualOriginalSourceGraph.originalFiniteSourcePairTarget_holds,
        `Poincare4D.ActualOriginalSourceGraph.originalFiniteSourcePairTarget)] do
    let some ci := env.find? p | throwError "Missing producer {p}"
    unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
    liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
