import H7SReviewR3
import H345SanityR3
import Lean

open Lean Elab Command
open Poincare4D Poincare4D.H345

universe u
example (LabelsAdmissible : H2F.Diagram106Labels → Prop) (labels : H2F.Diagram106Labels) :
    LabelsAdmissible labels →
      OwnH1LeavesR22 → OwnH2LeavesR2 labels → OwnH345LeavesR3 labels → OwnH67LeavesR3 labels →
      Section10Skeleton.H9Target.{u} :=
  poincare_of_all_named_leaves_R3 LabelsAdmissible labels

example : H7S.flipEven = true := rfl
example : H7S.R3.flipEven = false := rfl

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let modules : Array Name := #[`H7SReviewR3, `H7SStatementsR3, `H7SAllSeamsR3, `H7SFrameR3,
    `H7SModelChainR3, `H7SModelItineraryR3, `H7SModelLeavesR3,
    `H345JointR3, `H345LeavesR3, `H345HuntChecksR3, `H345SanityR3]
  let mut owned : Array Name := #[]
  for mod in modules do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing R3 module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  for n in owned do
    let some ci := env.constants.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Prohibited flag on {n}"
    if (n.toString.splitOn "_unsafe_rec").length > 1 then
      throwError "Generated recursion companion {n}"

  let used (ci : ConstantInfo) : Array Name :=
    ci.type.getUsedConstants ++ ((ci.value? true).map fun value => value.getUsedConstants).getD #[]

  let closure (roots : Array Name) (known : Std.HashSet Name) :
      CommandElabM (Std.HashSet Name) := do
    let mut pending := roots
    let mut seen := known
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown kernel dependency {n}"
      if ci.isUnsafe || ci.isPartial || (ci.isAxiom && !allowed.contains n) then
        throwError "Prohibited kernel dependency {n}"
      for d in used ci do
        unless seen.contains d do pending := pending.push d
    return seen

  let direct (root : Name) (needs : Array Name) : CommandElabM Unit := do
    unless owned.contains root do throwError "Missing owned root {root}"
    let some ci := env.find? root | throwError "Missing declaration {root}"
    let ds := used ci
    for n in needs do
      unless ds.contains n do throwError "{root} does not directly use {n}"

  let root := `Poincare4D.H345.poincare_of_all_named_leaves_R3
  unless owned.contains root do throwError "Missing R3 master theorem"
  let master ← closure #[root] {}
  for n in #[
    `Poincare4D.H345.R3.checkedCellular,
    `Poincare4D.H345.R2.Action.source,
    `Poincare4D.H7S.R3.h7Target_of_sourceLeaves,
    `Poincare4D.H7S.R3.itinerary_of_leaves,
    `Poincare4D.H7S.R3.allSeamsAdapter_holds,
    `Poincare4D.Section10H6.cancellationProductTarget_holds,
    `Poincare4D.Section10H6.chunkTrajectoryBridgeTarget_holds,
    `Poincare4D.TopChainTerminal.terminal_of_ownProduct] do
    unless master.contains n do throwError "R3 master theorem does not use {n}"

  let packed ← closure #[`Poincare4D.H345.H345CertificateR3.mk,
    `Poincare4D.H345.R3.ExportDraft.mk, `Poincare4D.H345.R3.ExportChecks.mk,
    `Poincare4D.H7S.R3.H67Leaves, `Poincare4D.H345.R3.h3_of_export] master
  for old in #[`Poincare4D.H2F.CompareTargetR2, `Poincare4D.H2F.compare2_ne_zero_of_two,
    `Poincare4D.H2F.compare3_ne_zero_of_three, `Poincare4D.H345.CharacteristicCompareLeaf,
    `Poincare4D.H345.H345CertificateR2.compare, `Poincare4D.H345.H345Certificate.characteristicCompare,
    `Poincare4D.H3.JointExportR4, `Poincare4D.H7S.flipEven,
    `Poincare4D.H7S.flowSystem, `Poincare4D.H7S.ExchangedSeamIncidence,
    `Poincare4D.H345.H5ReadR4, `Poincare4D.H3.FinalBeltDataR4, `Poincare4D.H456.PortH6.ActionR4] do
    if packed.contains old then
      throwError "Legacy dependency in R3 proof or constructor: {old}"

  if master.contains `Poincare4D.H345.R2.BeltData.plus then
    throwError "The H9 proof consumes the old plus-belt provenance"

  direct `Poincare4D.H345.R3.h3b_of_export #[
    `Poincare4D.H3.nonsingular_of_cellular, `Poincare4D.H3.excisionR4]
  direct `Poincare4D.H7SReviewR3.not_h67Leaves_of_even_preChunk_side_upper_off_bottom #[
    `Poincare4D.H7SReviewR3.not_seamPastingLeaf_of_even_upper_off_bottom,
    `Poincare4D.H7SReviewR3.side_upper_transferred_to_exchanged]
  direct `Poincare4D.H7SReviewR3.not_seamPastingLeaf_of_even_upper_off_bottom #[
    `Poincare4D.H7SReviewR3.even_upper_subset_bottom_of_itineraryRemainder]
  direct `Poincare4D.H7SReviewR3.even_upper_subset_bottom_of_itineraryRemainder #[`Poincare4D.H7S.flowSystem]
  direct `Poincare4D.H7S.R3.even_preChunk_side_lower_subset_bottom #[
    `Poincare4D.H7S.R3.even_raw_lower_subset_bottom,
    `Poincare4D.H345.R2.ExchangedChunk.side_chart_eq]
  direct `Poincare4D.H7S.R3.Model.h67Leaves_populated_seams #[
    `Poincare4D.H7S.R3.Model.both_model_seams, `Poincare4D.H7S.R3.Model.same_carrier]
  direct `Poincare4D.H345.R3.minus_support_model #[`Poincare4D.R11F.activeAmbientModel_nonempty]
  direct `Poincare4D.H345.R3.jointActiveModel_populated_unbounded #[
    `Poincare4D.H345.R3.no_cover_of_eventually_empty]
  direct `Poincare4D.H345.R3.no_cover_of_eventually_empty #[
    `Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization.cap_euclidean]
  direct `Poincare4D.H7S.R3.Model.threeChunk_component_has_no_seed #[
    `Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization.cap_euclidean]
  direct `Poincare4D.H345.R3.unmatched_minus_hit_mem_repaired_support #[
    `Poincare4D.H345.R2.BSide.support, `Poincare4D.H345.R2.XSide.delta]
  direct `Poincare4D.H345.R3.jointActiveModel_trapped_plus_empty #[
    `Poincare4D.H345.R3.jointActiveModel_no_trapped_plus]
  direct `Poincare4D.H345.R3.jointActiveModel_no_trapped_plus #[
    `Poincare4D.H345.R3.h5Read_empty_of_forward_trapped_plus]
  direct `Poincare4D.H345.R3.h5Read_empty_of_forward_trapped_plus #[`Poincare4D.H345.R2.BeltData.plus]
  let deps ← closure owned packed
  liftIO <| IO.println s!"H345AuditR3 PASS: {owned.size} owned, {deps.size} closure, H9 {master.size}, axioms {allowed.filter fun n => deps.contains n}"
