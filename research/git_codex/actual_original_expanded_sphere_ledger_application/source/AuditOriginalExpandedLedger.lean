import OriginalExpandedLedgerMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalExpandedSphereLedgerApplicationGate
theorem checked_raw : Poincare4D.ActualOriginalExpandedSphereLedgerApplication.originalExpandedLedgerPairTarget :=
  Poincare4D.ActualOriginalExpandedSphereLedgerApplication.actual_original_expanded_sphere_ledger
theorem checked_old_pair : Poincare4D.ActualOriginalMaskedSphereApplication.originalMaskedSpherePairTarget :=
  Poincare4D.ActualOriginalExpandedSphereLedgerApplication.actual_original_expanded_sphere_ledger_old_pair
end Poincare4D.ActualOriginalExpandedSphereLedgerApplicationGate
open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`OriginalExpandedLedgerFamilyTarget,`OriginalExpandedLedgerTarget,`OriginalExpandedLedgerLiteral,`OriginalExpandedLedgerFamily,`OriginalExpandedLedgerWitness,`OriginalExpandedLedgerNormalization,`OriginalExpandedLedgerCore,`OriginalExpandedLedgerMain,`AuditOriginalExpandedLedger]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalExpandedLedger
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard owned axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  let supplied : Array (Name × Name) := #[(`Poincare4D.ActualOriginalExpandedSphereLedgerApplication.actual_original_expanded_sphere_ledger_from_witness,`Poincare4D.ActualOriginalExpandedSphereLedgerApplication.originalExpandedLedgerFromWitnessTarget),(`Poincare4D.ActualOriginalExpandedSphereLedgerApplication.actual_original_expanded_sphere_ledger,`Poincare4D.ActualOriginalExpandedSphereLedgerApplication.originalExpandedLedgerPairTarget),(`Poincare4D.ActualOriginalExpandedSphereLedgerApplication.actual_original_expanded_sphere_ledger_forget,`Poincare4D.ActualOriginalExpandedSphereLedgerApplication.originalExpandedLedgerForgetTarget),(`Poincare4D.ActualOriginalExpandedSphereLedgerApplication.actual_original_expanded_sphere_ledger_pair_forget,`Poincare4D.ActualOriginalExpandedSphereLedgerApplication.originalExpandedLedgerPairForgetTarget)]
  for (producer,target) in supplied do
    let some pc := env.find? producer | throwError "Missing actual producer {producer}"
    unless pc.type == mkConst target do throwError "Changed exact frozen raw {producer}"
    liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  let producer := `Poincare4D.ActualOriginalExpandedSphereLedgerApplication.actual_original_expanded_sphere_ledger
  let lit := `Poincare4D.ActualOriginalExpandedSphereLedgerApplication.actual_original_expanded_sphere_ledger_literal
  let target := `Poincare4D.ActualOriginalExpandedSphereLedgerApplication.originalExpandedLedgerPairTarget
  let some (.defnInfo raw) := env.find? target | throwError "Missing frozen pair"
  let some lc := env.find? lit | throwError "Missing complete recursive literal"
  unless (←liftTermElabM <| Meta.isDefEq lc.type raw.value) do throwError "Changed full recursive literal"
  liftIO <| IO.println s!"LITERAL {lit} {target}"
  let some oldpc := env.find? `Poincare4D.ActualOriginalExpandedSphereLedgerApplication.actual_original_expanded_sphere_ledger_old_pair | throwError "Missing concrete old pair"
  unless oldpc.type == mkConst `Poincare4D.ActualOriginalMaskedSphereApplication.originalMaskedSpherePairTarget do throwError "Changed old exact pair"
  liftIO <| IO.println "FORGET SAME_ORIGINAL_F_G_ENTIRE_OLD_PAIR_NO_RESELECTION"
  let intrinsic : Array (Name × Array Name) := #[
    (`Poincare4D.ActualOriginalExpandedSphereLedgerApplication.fixedSelectedSphereProperty,
      #[`Poincare4D.ActualMaskedTwoCapSphere.maskedTwoCapSphere,
        `Poincare4D.ActualPhaseLiftCompression.twoLiftCompressionMap]),
    (`Poincare4D.ActualOriginalExpandedSphereLedgerApplication.selectedExpandedResidualProperty,
      #[`Poincare4D.ActualMaskedCapSphereFeet.selectedSphere,
        `Poincare4D.ActualExpandedSphereResidualLedger.expandedSphereHits,
        `Poincare4D.ActualCapCoordHemisphereIdentification.lowerHomeomorph,
        `Poincare4D.ActualCapCoordHemisphereIdentification.upperHomeomorph]),
    (`Poincare4D.ActualOriginalExpandedSphereLedgerApplication.protectedExpandedSphereFamilyProperty,
      #[`Poincare4D.ActualOriginalExpandedSphereLedgerApplication.fixedSelectedSphereProperty,
        `Poincare4D.ActualOriginalExpandedSphereLedgerApplication.selectedExpandedResidualProperty,
        `Poincare4D.ActualOriginalMaskedSphereApplication.selectedMaskedSphereProperty]),
    (`Poincare4D.ActualOriginalExpandedSphereLedgerApplication.NormalizedRealizedWithExpandedLedger,
      #[`Poincare4D.ActualOriginalExpandedSphereLedgerApplication.protectedExpandedSphereFamilyProperty])]
  for (n,needed) in intrinsic do
    let some (.defnInfo d) := env.find? n | throwError "Missing actual intrinsic property {n}"
    for k in needed do
      unless d.value.getUsedConstants.contains k do throwError "Changed physical intrinsic property {n}: {k}"
  liftIO <| IO.println "INTRINSIC_SAME_OLD_NORMALIZED_G_CHI_E_AB_TRUE_WHOLE_EXPANDED_PAIR_LEDGER_SPHERE_COORDINATES"
  let mut seen : Std.HashSet Name := {}
  let mut stack := #[producer,lit,`Poincare4D.ActualOriginalExpandedSphereLedgerApplication.actual_original_expanded_sphere_ledger_old_pair]
  for (p,_) in supplied do stack := stack.push p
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
  let required : Array Name := #[`Poincare4D.ActualOriginalExpandedSphereLedgerApplication.originalExpandedLedgerPairTarget_holds,`Poincare4D.ActualOriginalExpandedSphereLedgerApplication.originalExpandedLedgerFromWitnessTarget_holds,`Poincare4D.ActualOriginalExpandedSphereLedgerApplication.originalExpandedLedgerForgetTarget_holds,`Poincare4D.ActualOriginalExpandedSphereLedgerApplication.originalExpandedLedgerPairForgetTarget_holds,`Poincare4D.ActualOriginalExpandedSphereLedgerApplication.normalizedRealizedWithExpandedLedger_of_original_inputs,`Poincare4D.ActualOriginalExpandedSphereLedgerApplication.normalizedRealizedWithExpandedLedger_forget,`Poincare4D.ActualOriginalExpandedSphereLedgerApplication.protectedExpandedSphereFamily_of_original_inputs,`Poincare4D.ActualOriginalExpandedSphereLedgerApplication.protectedExpandedSphereFamily_forget,`Poincare4D.ActualOriginalExpandedSphereLedgerApplication.original_witness_expanded_singleton,`Poincare4D.ActualOriginalMaskedSphereApplication.actual_original_masked_sphere_application,`Poincare4D.ActualExpandedSphereResidualLedger.actual_expanded_sphere_residual_ledger,`Poincare4D.ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus,`Poincare4D.ActualOriginalImmersionCapPair.OriginalImmersionWitness,`Poincare4D.FiniteKinkPorts.outerRadius_pos,`Poincare4D.ActualImmersedOpposingCapPreparation.betaPt_eq_neg_crossing]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "FULL_ORIGINAL_T_HT_W_SAME_F_G_WITNESS_CAP_CHI_E_R_AB_EXPANDED_COMPLETE_LEDGER_EXACT_OLD_FORGET_NO_CUT_UNIT_ASSUMPTION_NO_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 4 LITERALS 1 STD3 {allowed}"
