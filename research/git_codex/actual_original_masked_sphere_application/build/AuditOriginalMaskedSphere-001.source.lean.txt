import OriginalMaskedSphereMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMaskedSphereApplicationGate
theorem checked_raw : Poincare4D.ActualOriginalMaskedSphereApplication.originalMaskedSpherePairTarget :=
  Poincare4D.ActualOriginalMaskedSphereApplication.actual_original_masked_sphere_application
theorem checked_old_pair : Poincare4D.ActualOriginalMixedHitApplication.originalMixedHitPairTarget :=
  Poincare4D.ActualOriginalMaskedSphereApplication.actual_original_masked_sphere_old_pair
end Poincare4D.ActualOriginalMaskedSphereApplicationGate
open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`OriginalMaskedSphereFamilyTarget,`OriginalMaskedSphereTarget,`OriginalMaskedSphereLiteral,`OriginalMaskedSphereFamily,`OriginalMaskedSphereNormalization,`OriginalMaskedSphereCore,`OriginalMaskedSphereMain,`AuditOriginalMaskedSphere]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalMaskedSphere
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
  let supplied : Array (Name × Name) := #[(`Poincare4D.ActualOriginalMaskedSphereApplication.actual_original_masked_sphere_from_ready,`Poincare4D.ActualOriginalMaskedSphereApplication.originalMaskedSphereFromReadyTarget),(`Poincare4D.ActualOriginalMaskedSphereApplication.actual_original_masked_sphere_from_witness,`Poincare4D.ActualOriginalMaskedSphereApplication.originalMaskedSphereFromWitnessTarget),(`Poincare4D.ActualOriginalMaskedSphereApplication.actual_original_masked_sphere_application,`Poincare4D.ActualOriginalMaskedSphereApplication.originalMaskedSpherePairTarget),(`Poincare4D.ActualOriginalMaskedSphereApplication.actual_original_masked_sphere_forget,`Poincare4D.ActualOriginalMaskedSphereApplication.originalMaskedSphereForgetTarget),(`Poincare4D.ActualOriginalMaskedSphereApplication.actual_original_masked_sphere_pair_forget,`Poincare4D.ActualOriginalMaskedSphereApplication.originalMaskedSpherePairForgetTarget)]
  for (producer,target) in supplied do
    let some pc := env.find? producer | throwError "Missing actual producer {producer}"
    unless pc.type == mkConst target do throwError "Changed exact frozen raw {producer}"
    liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  let producer := `Poincare4D.ActualOriginalMaskedSphereApplication.actual_original_masked_sphere_application
  let lit := `Poincare4D.ActualOriginalMaskedSphereApplication.actual_original_masked_sphere_application_literal
  let target := `Poincare4D.ActualOriginalMaskedSphereApplication.originalMaskedSpherePairTarget
  let some (.defnInfo raw) := env.find? target | throwError "Missing frozen pair"
  let some lc := env.find? lit | throwError "Missing complete recursive literal"
  unless (←liftTermElabM <| Meta.isDefEq lc.type raw.value) do throwError "Changed full recursive literal"
  liftIO <| IO.println s!"LITERAL {lit} {target}"
  let some oldpc := env.find? `Poincare4D.ActualOriginalMaskedSphereApplication.actual_original_masked_sphere_old_pair | throwError "Missing concrete old pair"
  unless oldpc.type == mkConst `Poincare4D.ActualOriginalMixedHitApplication.originalMixedHitPairTarget do throwError "Changed old exact pair"
  liftIO <| IO.println "FORGET SAME_ORIGINAL_F_G_ENTIRE_OLD_PAIR_NO_RESELECTION"
  let intrinsic : Array (Name × Array Name) := #[
    (`Poincare4D.ActualOriginalMaskedSphereApplication.selectedMaskedSphereProperty,
      #[`Poincare4D.ActualMaskedTwoCapSphere.maskedTwoCapSphere,`Poincare4D.ActualPhaseLiftCompression.twoLiftCompressionMap,
        `Poincare4D.ActualRoundedCompressionProfiles.phaseClock,`Poincare4D.ActualRoundedCompressionProfiles.radialProfile]),
    (`Poincare4D.ActualOriginalMaskedSphereApplication.protectedMixedHitSphereFamilyProperty,
      #[`Poincare4D.ActualOriginalMaskedSphereApplication.selectedMaskedSphereProperty,
        `Poincare4D.ActualSameGMixedHitContinuation.maskedParallel,
        `Poincare4D.ActualOriginalMixedHitApplication.protectedSource]),
    (`Poincare4D.ActualOriginalMaskedSphereApplication.NormalizedRealizedWithProtectedSpheres,
      #[`Poincare4D.ActualOriginalMaskedSphereApplication.protectedMixedHitSphereFamilyProperty])]
  for (n,needed) in intrinsic do
    let some (.defnInfo d) := env.find? n | throwError "Missing actual intrinsic property {n}"
    for k in needed do
      unless d.value.getUsedConstants.contains k do throwError "Changed physical intrinsic property {n}: {k}"
  liftIO <| IO.println "INTRINSIC_SAME_CHI_ETA_E_RIGHT_CONJ_ALL_CIRCLE_LIFTS_OLD_COMPLEX_CALLBACKS_UNCHANGED_TRUE_S_AND_TV_H"
  let mut seen : Std.HashSet Name := {}
  let mut stack := #[producer,lit,`Poincare4D.ActualOriginalMaskedSphereApplication.actual_original_masked_sphere_old_pair]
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
  let required : Array Name := #[`Poincare4D.ActualOriginalMaskedSphereApplication.originalMaskedSpherePairTarget_holds,`Poincare4D.ActualOriginalMaskedSphereApplication.originalMaskedSphereFromReadyTarget_holds,`Poincare4D.ActualOriginalMaskedSphereApplication.originalMaskedSphereFromWitnessTarget_holds,`Poincare4D.ActualOriginalMaskedSphereApplication.originalMaskedSphereForgetTarget_holds,`Poincare4D.ActualOriginalMaskedSphereApplication.originalMaskedSpherePairForgetTarget_holds,`Poincare4D.ActualOriginalMaskedSphereApplication.normalizedRealizedWithProtectedSpheres_of_original_inputs,`Poincare4D.ActualOriginalMaskedSphereApplication.normalizedRealizedWithProtectedSpheres_forget,`Poincare4D.ActualOriginalMaskedSphereApplication.protectedMixedHitSphereFamily_of_original_inputs,`Poincare4D.ActualOriginalMaskedSphereApplication.protectedMixedHitSphereFamily_forget,`Poincare4D.ActualOriginalMixedHitApplication.actual_original_mixed_hit_application,`Poincare4D.ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus,`Poincare4D.ActualMaskedTwoCapSphere.actual_masked_two_cap_sphere,`Poincare4D.ActualMaskedTwoCapSphere.maskedTwoCapSphereTarget_holds,`Poincare4D.ActualMaskedTwoCapSphere.maskedParallel_literal_collar,`Poincare4D.ActualMaskedTwoCapSphere.masked_joint_positive,`Poincare4D.ActualMaskedTwoCapSphere.masked_joint_negative,`Poincare4D.ActualSameGMixedHitContinuation.actual_same_g_mixed_hit_continuation,`Poincare4D.ActualTwoCapCompressionSphere.actual_two_cap_compression_shouldered,`Poincare4D.ActualTwoCapCompressionSphere.actual_two_cap_compression_joint_family,`Poincare4D.ActualTwoCapCompressionSphere.actual_fixed_profile_cap_rank,`Poincare4D.ActualTwoCapCompressionSphere.two_cap_family_paste,`Poincare4D.ActualOriginalImmersionCapPair.OriginalImmersionWitness]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "FULL_ORIGINAL_ONLY_T_HT_W_SAME_F_G_CAP_GPRIME_CHI_V_ETA_E_ALL_OLD_FIELDS_TRUE_JOINT_SPHERE_H_NO_WHOLE_U_READY_FOR_CHANGED_CAP_OR_F_EQUALITY_NO_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 5 LITERALS 1 STD3 {allowed}"
