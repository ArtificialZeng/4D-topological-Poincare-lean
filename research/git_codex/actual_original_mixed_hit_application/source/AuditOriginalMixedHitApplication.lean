import OriginalMixedHitApplicationMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMixedHitApplicationGate
theorem checked_pair : Poincare4D.ActualOriginalMixedHitApplication.originalMixedHitPairTarget :=
  Poincare4D.ActualOriginalMixedHitApplication.actual_original_mixed_hit_application
theorem checked_entire_old_pair : Poincare4D.ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerPairTarget :=
  Poincare4D.ActualOriginalMixedHitApplication.actual_original_mixed_hit_old_pair
end Poincare4D.ActualOriginalMixedHitApplicationGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`OriginalMixedHitApplicationTarget,`OriginalMixedHitApplicationExpansion,`OriginalMixedHitApplicationGeometry,`OriginalMixedHitApplicationNormalization,`OriginalMixedHitApplicationCore,`OriginalMixedHitApplicationMain,`AuditOriginalMixedHitApplication]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalMixedHitApplication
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
  let producers : Array Name := #[`Poincare4D.ActualOriginalMixedHitApplication.actual_original_protected_source_facts,`Poincare4D.ActualOriginalMixedHitApplication.actual_original_mixed_hit_from_witness,`Poincare4D.ActualOriginalMixedHitApplication.actual_original_mixed_hit_application,`Poincare4D.ActualOriginalMixedHitApplication.actual_original_mixed_hit_forget,`Poincare4D.ActualOriginalMixedHitApplication.actual_original_mixed_hit_pair_forget,`Poincare4D.ActualOriginalMixedHitApplication.actual_original_mixed_hit_application_as_literal]
  let targets : Array Name := #[`Poincare4D.ActualOriginalMixedHitApplication.originalProtectedSourceFactsTarget,`Poincare4D.ActualOriginalMixedHitApplication.originalMixedHitFromWitnessTarget,`Poincare4D.ActualOriginalMixedHitApplication.originalMixedHitPairTarget,`Poincare4D.ActualOriginalMixedHitApplication.originalMixedHitForgetTarget,`Poincare4D.ActualOriginalMixedHitApplication.originalMixedHitPairForgetTarget,`Poincare4D.ActualOriginalMixedHitApplication.originalMixedHitPairLiteralTarget]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw type {producers[i]!}"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
  let some (.defnInfo raw) := env.find? `Poincare4D.ActualOriginalMixedHitApplication.originalMixedHitPairTarget | throwError "Missing full original raw"
  let some literal := env.find? `Poincare4D.ActualOriginalMixedHitApplication.actual_original_mixed_hit_application_literal | throwError "Missing full recursive literal"
  unless (←liftTermElabM <| Meta.isDefEq literal.type raw.value) do throwError "Changed recursive full literal"
  liftIO <| IO.println "LITERAL FULL_RECURSIVE_ORIGINAL_WITNESS_READY_NORMALIZED_PARAMETER_FAMILY"
  let some old := env.find? `Poincare4D.ActualOriginalMixedHitApplication.actual_original_mixed_hit_old_pair | throwError "Missing old original pair forget"
  unless old.type == mkConst `Poincare4D.ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerPairTarget do throwError "Changed entire old original pair type"
  liftIO <| IO.println "FORGET EXACT_ENTIRE_OLD_ORIGINAL_PAIR_SAME_F_G_WITNESS_READY"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ #[`Poincare4D.ActualOriginalMixedHitApplication.actual_original_mixed_hit_application_literal,`Poincare4D.ActualOriginalMixedHitApplication.actual_original_mixed_hit_old_pair]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial actual closure {n}"
      if let some impl := Lean.Compiler.getImplementedBy? env n then
        let runtime : Array Name := #[`Lean.Name.anonymous,`Lean.Name.str,`Nat.repr,`List.attachWith,`Array.foldlM]
        unless runtime.contains n do throwError "Mathematical implementedBy actual closure {n}: {impl}"
        liftIO <| IO.println s!"INHERITED_RUNTIME_MAPPING {n} {impl}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[`Poincare4D.ActualOriginalMixedHitApplication.originalProtectedSourceFactsTarget_holds,`Poincare4D.ActualOriginalMixedHitApplication.protectedSource_compact,`Poincare4D.ActualOriginalMixedHitApplication.protectedSource_nonempty,`Poincare4D.ActualOriginalMixedHitApplication.original_annulus_in_protectedSource,`Poincare4D.ActualOriginalMixedHitApplication.compactSourceCollar_in_protectedSource,`Poincare4D.ActualOriginalMixedHitApplication.marked_annulus_in_protectedSource,`Poincare4D.ActualOriginalMixedHitApplication.protectedSource_clear_of_band,`Poincare4D.ActualOriginalMixedHitApplication.mixed_left_interior_of_band,`Poincare4D.ActualOriginalMixedHitApplication.mixed_right_interior_of_closed_feet,`Poincare4D.ActualOriginalMixedHitApplication.normalizedRealizedWithProtectedMixedHits_of_original_inputs,`Poincare4D.ActualOriginalMixedHitApplication.normalizedRealizedWithProtectedMixedHits_forget,`Poincare4D.ActualOriginalMixedHitApplication.normalizedMixedHits_for_original_cut,`Poincare4D.ActualOriginalMixedHitApplication.originalMixedHitFromWitnessTarget_holds,`Poincare4D.ActualOriginalMixedHitApplication.originalMixedHitPairTarget_holds,`Poincare4D.ActualOriginalMixedHitApplication.originalMixedHitForgetTarget_holds,`Poincare4D.ActualOriginalMixedHitApplication.originalMixedHitPairForgetTarget_holds,`Poincare4D.ActualSameGMixedHitContinuation.actual_same_g_mixed_hit_continuation,`Poincare4D.ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerPairTarget_holds,`Poincare4D.ActualSupportedTwoStageSDR.SupportedTwoStageSDR.domain_open,`Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.zero,`Poincare4D.ActualGlobalPlumbingCompatibility.CompatiblePlumbingData.source_sub]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_NONEMPTY_K_COMPACT_WHOLE_ORIGINAL_ANNULUS_CLOSED_COLLAR_MARKED_THICKENING_TRUE_CLEARANCE_BOTH_SOURCE_INTERIORS_SAME_U_DOMAIN_OPEN_DELTA_ZERO_IMAGE"
  liftIO <| IO.println "SAME_ORIGINAL_F_G_D0_CAP_A_Q_QC_PCAP_GCAP_NORMALIZED_FINAL_GPRIME_INSIDE_SAME_EXISTENTIAL_ENTIRE_OLD_CALLBACKS_ONLY_FOR_OLD_CAP_NO_CHANGED_READY_NO_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {producers.size} LITERALS 1 STD3 {allowed}"
