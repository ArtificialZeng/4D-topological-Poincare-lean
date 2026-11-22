import MHAFinalBelt
import MHAB3Traces
import MHALiveSupport
import MHAH7SOrient
import MHAExistentialTrap
import Lean

open Lean Elab Command
open Poincare4D Poincare4D.MHA Poincare4D.H345

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let modules : Array Name := #[
    `MHAFinalBelt, `MHAB3Traces, `MHALiveSupport, `MHAH7SOrient, `MHAExistentialTrap]
  let mut owned : Array Name := #[]
  for mod in modules do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing MHA module {mod}"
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

  let checkRoute (root : Name) (needs : Array Name) : CommandElabM Nat := do
    unless owned.contains root do throwError "Missing owned root {root}"
    let deps ← closure #[root]
    for n in needs do
      unless deps.contains n do throwError "{root} does not depend on {n}"
    return deps.size

  let _ ← checkRoute `Poincare4D.MHA.h5Read_empty_of_forward_trapped_plus #[
    `Poincare4D.H345.H5ReadR4, `Poincare4D.H3.FinalBeltDataR4.plus, `Poincare4D.H3.FlowExportR3.strict]
  let _ ← checkRoute `Poincare4D.MHA.h5Read_empty_of_odd_B_connecting #[
    `Poincare4D.H3.ConnectingR4, `Poincare4D.H3.handleCenterR4, `Poincare4D.H345.H5ReadR4]
  let _ ← checkRoute `Poincare4D.MHA.b3a_b3b_forces_disjoint_traces #[
    `Poincare4D.H2F.B3aTargetR2, `Poincare4D.H2F.B3bTargetR2, `Poincare4D.H2F.NativeCutR2.onlyCritical]
  let _ ← checkRoute `Poincare4D.MHA.b3a_b3b_forces_disjoint_tubes #[
    `Poincare4D.H2R5.CanonicalPresentationR5.ascendingTube,
    `Poincare4D.H2R5.CanonicalPresentationR5.descendingTube]
  let _ ← checkRoute `Poincare4D.MHA.liveWholeMotion_refuted_by_zero_towers_raw_B_hit #[
    `Poincare4D.H345.LiveWholeMotionLeaf, `Poincare4D.H3.OneMoveActionR4.offB]
  let _ ← checkRoute `Poincare4D.MHA.liveWholeMotion_refuted_by_unmatched_Kminus_hit #[
    `Poincare4D.H345.LiveWholeMotionLeaf, `Poincare4D.H345.XSideR4.delta]
  let _ ← checkRoute `Poincare4D.MHA.not_h67Leaves_of_even_preChunk_side_upper_off_bottom #[
    `Poincare4D.H7S.H67Leaves, `Poincare4D.H7S.ItineraryRemainder, `Poincare4D.H7S.flipEven,
    `Poincare4D.H456.PortH6.ExchangedChunkR4.side_chart_eq]
  let _ ← checkRoute `Poincare4D.MHA.exists_e1R2_nonconsecutive_uncovered #[
    `Poincare4D.H2F.E1SelectionR2, `Poincare4D.H2F.Windows.whole]
  let _ ← checkRoute `Poincare4D.MHA.e2IncidenceR2_chunk0_blind #[
    `Poincare4D.H2F.E2IncidenceR2, `Poincare4D.H2F.LegacySlabsR2]
  let _ ← checkRoute `Poincare4D.MHA.slabLevelsR2_empty_of_empty_slabs0 #[
    `Poincare4D.H3.SlabLevelsR2]
  let _ ← checkRoute `Poincare4D.MHA.degenerate_labels_inherited_empty #[
    `Poincare4D.H2F.Diagram106Labels]

  let deps ← closure owned
  let usedAxioms := allowed.filter fun n => deps.contains n
  liftIO <| IO.println s!"MHAAudit PASS: {owned.size} owned declarations across {modules.size} modules, {deps.size} transitive deps, axioms {usedAxioms}"
