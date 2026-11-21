import H345MasterR4
import H67AssemblyR4
import H345SanityR4
import Lean

open Lean Elab Command
open Poincare4D Poincare4D.H345 Poincare4D.H345.R4

universe u

example (LabelsAdmissible : H2F.Diagram106Labels → Prop) (labels : H2F.Diagram106Labels)
    (K : H3Policy labels) :
    LabelsAdmissible labels → OwnH1LeavesR22 → OwnH2LeavesR2 labels →
      OwnH345LeavesR4 K → OwnH67LeavesR4 K → Section10Skeleton.H9Target.{u} :=
  fun hl => poincare_of_all_named_leaves_R4 LabelsAdmissible labels hl K

example : H7S.R3.flipEven = false := rfl

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let modules : Array Name := #[
    `H345SelectedR4, `H345MotionR4, `H345FramingR4, `H345CompatibleR4, `H345H6R4,
    `H345LeavesR4, `H345MasterR4, `H67ExchangeR4, `H67CarrierR4, `H67AssemblyR4,
    `H345SanityR4]
  let mut owned : Array Name := #[]
  for mod in modules do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing R4 module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Prohibited declaration flag on {n}"
    if (n.toString.splitOn "_unsafe_rec").length > 1 then
      throwError "Generated recursion companion {n}"
  let used (ci : ConstantInfo) : Array Name :=
    ci.type.getUsedConstants ++ ((ci.value? true).map fun e => e.getUsedConstants).getD #[]
  let check (roots : Array Name) : CommandElabM (Std.HashSet Name) := do
    let mut pending := roots
    let mut seen : Std.HashSet Name := {}
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      unless seen.contains n do
        seen := seen.insert n
        let some ci := env.find? n | throwError "Unknown kernel dependency {n}"
        if ci.isUnsafe || ci.isPartial || (ci.isAxiom && !allowed.contains n) then
          throwError "Prohibited kernel dependency {n}"
        for d in used ci do
          unless seen.contains d do pending := pending.push d
    return seen

  let master := `Poincare4D.H345.poincare_of_all_named_leaves_R4
  let live := `Poincare4D.H67.R4.h67At_of_exchange_leaves_R4
  let liveRead := `Poincare4D.H345.R4.H345CertificateR4.live
  let includeRoots := #[master, live, liveRead, `Poincare4D.H345.R4.selectedNonsingularity,
    `Poincare4D.H345.R4.Action.boundary, `Poincare4D.H345.R4.Action.level,
    `Poincare4D.H345.R4.Action.whitneyFormula]
  for n in includeRoots do
    unless owned.contains n do throwError "Missing owned root {n}"
  let core ← check includeRoots
  for n in #[
    `Poincare4D.H3X.IdentOnR5,
    `Poincare4D.H345.R4.H4WhitneyFramingLeaf,
    `Poincare4D.H345.R4.CompatibleH5,
    `Poincare4D.R11F.R3.BeltWindowsR3.belts,
    `Poincare4D.R11F.R3.plusSource_clear,
    `Poincare4D.R11F.R3.FinalPairingR3,
    `Poincare4D.H345.R2.whole_level_of_phases,
    `Poincare4D.H345.R2.whole_boundary_of_phases,
    `Poincare4D.H67.R4.exchangeFamily_of_h56,
    `Poincare4D.H7S.R3.allSeamsAdapter_holds,
    `Poincare4D.Section10H6.cancellationProductTarget_holds,
    `Poincare4D.Section10H6.chunkTrajectoryBridgeTarget_holds] do
    unless core.contains n do throwError "Missing R4 kernel read {n}"
  for n in #[
    `Poincare4D.H345.R3.ExportChecks.identified, `Poincare4D.H3X.reflected_g0,
    `Poincare4D.H67.R3.live_active_empty, `Poincare4D.H67.R3.live_carrier_eq_preChunk,
    `Poincare4D.H345.H5ReadR4, `Poincare4D.H345.R2.H5Read, `Poincare4D.H345.R2.FinalBeltsLeaf,
    `Poincare4D.H3.FinalBeltDataR4, `Poincare4D.H2F.CompareTargetR2,
    `Poincare4D.H7S.flipEven] do
    if core.contains n then throwError "Legacy read in R4 kernel closure: {n}"

  let tests ← check #[
    `Poincare4D.H345.R4.active_R4_excludes_R3_export,
    `Poincare4D.H345.R4.active_R4_excludes_legacy_compare,
    `Poincare4D.H345.R4.raw_trap_requires_surgery_and_support,
    `Poincare4D.H345.R4.selected_target_excludes_regular_return,
    `Poincare4D.H345.R4.signed_plus_source_height,
    `Poincare4D.H345.R4.live_empty_at_nonconstant_characteristic,
    `Poincare4D.H345.R4.whitney_phase_moves_active_hit,
    `Poincare4D.H345.R4.selected_ident_component_nonempty,
    `Poincare4D.H345.R4.moved_belt_component_nonempty,
    `Poincare4D.H345.R4.oriented_exchange_component_nonempty,
    `Poincare4D.H345.R4.r4_exchange_populated_unbounded,
    `Poincare4D.H67.R4.active_transfer_nonempty,
    `Poincare4D.H67.R4.even_preChunk_side_lower_subset_bottom]
  logInfo m!"R4 audit passed, R4 owned={owned.size}, core closure={core.size}, checks closure={tests.size}"

#print axioms poincare_of_all_named_leaves_R4
