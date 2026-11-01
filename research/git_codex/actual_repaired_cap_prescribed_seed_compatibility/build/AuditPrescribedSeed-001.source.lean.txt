import PrescribedSeedMain
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRepairedCapPrescribedSeedCompatibilityGate
theorem checked_chosen : ActualRepairedCapPrescribedSeedCompatibility.repairedSelectedSeedCompatibilityTarget :=
  ActualRepairedCapPrescribedSeedCompatibility.actual_repaired_cap_prescribed_seed_compatibility
end Poincare4D.ActualRepairedCapPrescribedSeedCompatibilityGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`PrescribedSeedTarget,`GivenCoordinatesZeroJet,`GivenCoordinatesSeedCore,`GivenCoordinatesSeedMain,`SelectedSelfPairs,`SelectedSelfCellRoom,`SelectedOpenBranches,`SelectedSelfPacket,`GivenSeedPlumbingJets,`GivenJetsSupportedFamily,`GivenAssemblyCompatibility,`GivenJetsGlobalCore,`PrescribedSeedCore,`PrescribedSeedMain,`AuditPrescribedSeed]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditPrescribedSeed
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard owned axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  let producers : Array Name := #[
    `Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.actual_given_smooth_coordinates_free_seed,
    `Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.actual_repaired_cap_prescribed_seed_compatibility]
  let targets : Array Name := #[
    `Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.givenSmoothCoordinatesFreeSeedTarget,
    `Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.repairedSelectedSeedCompatibilityTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.actual_given_smooth_coordinates_free_seed_literal,
    `Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.actual_repaired_cap_prescribed_seed_compatibility_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals ++ #[`Poincare4D.ActualRepairedCapPrescribedSeedCompatibilityGate.checked_chosen]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe actual closure {n}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.givenSmoothCoordinatesFreeSeedTarget_holds,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.given_coordinates_zero_jet,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.repairedSelectedSeedCompatibilityTarget_holds,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.selected_self_packet_of_family,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.matching_endpoints_fixed,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.selectedSelfPair,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.selectedSelfPair_injective,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.selectedRepresentatives,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.selectedPhysicalEquiv,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.selectedPair_of_equiv,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.selected_physical_labels,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.selected_images_injective,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.selected_representatives_finite,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.selected_image_range,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.selected_orbits,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.selectedNormalForm,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.selectedNormalForm_chart,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.selectedNormalForm_radius,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.rebaseSelfNormalForm,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.rebaseSelfNormalForm_chart,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.rebaseSelfNormalForm_radius,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.selected_self_cell_open_room,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.selected_open_branches_holds,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.given_free_plumbing_jets,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.given_jets_supported_family,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.assemble_compatibility_preserving_jets,`Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.given_jets_global_compatibility]
  for n in required do
    unless seen.contains n do throwError "Missing actual own supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  let foreignSuffixes : Array String := #["native_normal_block","subordinateNativeAtlasTarget_holds",
    "constructed_normal_family_smooth","weighted_master_normal_first_jet","native_product_jet_equiv",
    "uniform_native_full_rank_room","compact_two_branch_exclusion","finitePlumbingRoomsTarget_holds",
    "actual_branch_jet","actual_supported_branch_piece","assemble_actual_family","actual_local_transition",
    "boundary_clean_pair_interior","actual_repaired_cap_native_ledger"]
  for suffix in foreignSuffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual foreign supplier ambiguous or missing: {suffix}, {actual}"
    liftIO <| IO.println s!"USES {actual[0]!}"
  liftIO <| IO.println "ACTUAL_SAME_SELECTED_SELF_CHARTS_RADII_LABELS_PHYSICAL_FREE_SEED_GLOBAL_G_NO_OLD_G_OR_WHOLE_FOOT_FRAME_OR_WHITNEY_CLAIM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+foreignSuffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
