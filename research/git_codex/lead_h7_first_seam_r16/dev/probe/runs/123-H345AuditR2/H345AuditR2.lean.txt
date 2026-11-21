import H345ReviewR2
import H345SanityR2
import H345CarrierR2
import H345BeltBridgeR2
import Lean

open Lean Elab Command
open Poincare4D Poincare4D.H345

universe u
example (labels : H2F.Diagram106Labels) :
    OwnH1LeavesR22 → OwnH2LeavesR2 labels → OwnH345LeavesR2 labels → OwnH67LeavesR2 labels →
      Section10Skeleton.H9Target.{u} :=
  poincare_of_all_named_leaves_R2 labels

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let modules : Array Name := #[`H345ReviewR2, `H345PlacementR2, `H345MotionR2,
    `H345PhaseR2, `H345H6R2, `H345CarrierR2, `H345BeltBridgeR2,
    `H345LeavesR2, `H345CompareR2, `H345SanityR2]
  let mut owned : Array Name := #[]
  for mod in modules do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing R2 module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Prohibited flag on {n}"
    if (n.toString.splitOn "_unsafe_rec").length > 1 then
      throwError "Generated recursion companion {n}"

  let closure (roots : Array Name) : CommandElabM (Std.HashSet Name) := do
    let mut pending := roots
    let mut seen : Std.HashSet Name := {}
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown kernel dependency {n}"
      if ci.isUnsafe || ci.isPartial || (ci.isAxiom && !allowed.contains n) then
        throwError "Prohibited kernel dependency {n}"
      for d in ci.type.getUsedConstants do
        unless seen.contains d do pending := pending.push d
      if let some value := ci.value? true then
        for d in value.getUsedConstants do
          unless seen.contains d do pending := pending.push d
    return seen

  let check (root : Name) (needs : Array Name) : CommandElabM (Std.HashSet Name) := do
    unless owned.contains root do throwError "Missing owned root {root}"
    let deps ← closure #[root]
    for n in needs do
      unless deps.contains n do throwError "{root} does not use {n}"
    return deps

  let master ← check `Poincare4D.H345.poincare_of_all_named_leaves_R2 #[
    `Poincare4D.H345.R2.h7Target_of_liveLeaves,
    `Poincare4D.H345.R2.Action.source,
    `Poincare4D.H7S.itinerary_of_leaves,
    `Poincare4D.H7S.allSeamsAdapter_holds,
    `Poincare4D.Section10H6.cancellationProductTarget_holds,
    `Poincare4D.Section10H6.chunkTrajectoryBridgeTarget_holds,
    `Poincare4D.TopChainTerminal.terminal_of_ownProduct]
  let packed ← closure #[
    `Poincare4D.H345.H345CertificateR2.mk, `Poincare4D.H345.R2.H5Read.mk,
    `Poincare4D.H345.R2.BSide.mk, `Poincare4D.H345.R2.BeltData.mk,
    `Poincare4D.H345.R2.CorrectedRequestRead.mk, `Poincare4D.H345.R2.Action.mk]
  for old in #[`Poincare4D.H345.H5ReadR4, `Poincare4D.H345.LiveWholeMotionLeaf,
    `Poincare4D.H3.FinalBeltDataR4, `Poincare4D.H456.PortH6.ActionR4,
    `Poincare4D.H2R5Port.WhitneyActionR3,
    `Poincare4D.H2R5Port.RemainingGeometryR3.whitney_formula,
    `Poincare4D.R10F.H4R4.PlacementInput,
    `Poincare4D.PlacementContractR3.RawStageComparison] do
    if master.contains old || packed.contains old then
      throwError "Legacy dependency at R2 root or constructor: {old}"

  let _ ← check `Poincare4D.H345.R2.Action.boundary #[
    `Poincare4D.H345.R2.whole_boundary_of_phases]
  let _ ← check `Poincare4D.H345.R2.Action.level #[
    `Poincare4D.H345.R2.whole_level_of_phases]
  let _ ← check `Poincare4D.H345.R2.Action.whitneyFormula #[
    `Poincare4D.H345.R2.WhitneyFormulaLeaf]
  let _ ← check `Poincare4D.H345.R2.correctedReturn_of_leaves #[
    `Poincare4D.R10F.Corrected.returnedRequest_of]
  let collision ← check `Poincare4D.H345.R2.jointActiveModel_empty #[
    `Poincare4D.H345.R2.joint_compare_has_no_handles,
    `Poincare4D.H345.R2.normalization_not_boundary,
    `Poincare4D.H345.R2.compare2_is_boundary,
    `Poincare4D.H2F.OrientedCellNormalizationR2.survives,
    `Poincare4D.H3.CellularExportR3.acyclic]
  let deps ← closure owned
  liftIO <| IO.println s!"H345AuditR2 PASS: {owned.size} owned, {deps.size} closure, H9 {master.size}, active conflict {collision.size}, axioms {allowed.filter fun n => deps.contains n}"
