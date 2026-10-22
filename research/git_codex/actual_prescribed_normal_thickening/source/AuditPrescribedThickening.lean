import PrescribedSelectedConsumer
import AuditPrescribedThickeningCP1
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`PrescribedThickeningTarget, `PrescribedThickeningCore, `PrescribedThickeningConsumer, `AuditPrescribedThickeningCP1, `PrescribedThickeningFinal, `PrescribedSelectedConsumer, `AuditPrescribedThickening]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditPrescribedThickening
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditPrescribedThickening
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditPrescribedThickening && m != `AuditPrescribedThickeningCP1 then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,c) in #[
    (`Poincare4D.ActualPrescribedNormalThickening.prescribedNativeThickeningTarget_holds,`Poincare4D.ActualSmoothNormalTrivialization.actualPrescribedNormalCompletionTarget_holds),
    (`Poincare4D.ActualPrescribedNormalThickening.prescribedNativeThickeningTarget_holds,`Poincare4D.ActualImmersedNormalThickening.native_normal_block),
    (`Poincare4D.ActualPrescribedNormalThickening.prescribedNativeThickeningTarget_holds,`Poincare4D.ActualImmersedNormalThickening.subordinateNativeAtlasTarget_holds),
    (`Poincare4D.ActualPrescribedNormalThickening.prescribedNativeThickeningTarget_holds,`Poincare4D.ActualImmersedNormalThickening.constructed_normal_family_smooth),
    (`Poincare4D.ActualPrescribedNormalThickening.prescribedNativeThickeningTarget_holds,`Poincare4D.ActualImmersedNormalThickening.weighted_master_normal_first_jet),
    (`Poincare4D.ActualPrescribedNormalThickening.prescribedNativeThickeningTarget_holds,`Poincare4D.ActualImmersedNormalThickening.native_product_jet_equiv),
    (`Poincare4D.ActualPrescribedNormalThickening.prescribedNativeThickeningTarget_holds,`Poincare4D.ActualImmersedNormalThickening.uniform_native_full_rank_room),
    (`Poincare4D.ActualPrescribedNormalThickening.exact_raw_prescribed_native_thickening,`Poincare4D.ActualPrescribedNormalThickening.prescribedNativeThickeningTarget_holds),
    (`Poincare4D.ActualPrescribedNormalThickening.originalSelectedPrescribedThickeningTarget_holds,`Poincare4D.ActualIntegerSmoothPrescribedBoundaryGerm.zero_prescribed_correction_smooth_germ),
    (`Poincare4D.ActualPrescribedNormalThickening.originalSelectedPrescribedThickeningTarget_holds,`Poincare4D.ActualHomotopyZeroExtension.homotopyZeroExtensionTarget_holds),
    (`Poincare4D.ActualPrescribedNormalThickening.originalSelectedPrescribedThickeningTarget_holds,`Poincare4D.ActualPrescribedNormalThickening.prescribedNativeThickeningTarget_holds),
    (`Poincare4D.ActualPrescribedNormalThickening.originalSelectedPrescribedThickeningTarget_holds,`Poincare4D.ActualGlobalNormalFrame.contractible_original_source),
    (`Poincare4D.ActualPrescribedNormalThickening.exact_raw_original_selected_prescribed_thickening,`Poincare4D.ActualPrescribedNormalThickening.originalSelectedPrescribedThickeningTarget_holds)] do
    let some ci := env.find? n | throwError "Missing actual declaration {n}"
    let value ← match ci with
      | .thmInfo i => pure i.value
      | .defnInfo i => pure i.value
      | _ => throwError "Expected actual body {n}"
    unless value.getUsedConstants.contains c do throwError "Missing actual supplier edge {n}, {c}"
    if value.getUsedConstants.contains `Poincare4D.ActualImmersedNormalThickening.originalImmersedNormalThickeningTarget_holds then
      throwError "Forbidden unrelated original filling producer {n}"
  for (n,m) in #[
    (`Poincare4D.ActualSmoothNormalTrivialization.actualPrescribedNormalCompletionTarget_holds,`PrescribedNormalCompletion),
    (`Poincare4D.ActualImmersedNormalThickening.uniform_native_full_rank_room,`NativeFullRankRoom),
    (`Poincare4D.ActualIntegerSmoothPrescribedBoundaryGerm.zero_prescribed_correction_smooth_germ,`IntegerSmoothGermZeroConsumer),
    (`Poincare4D.ActualHomotopyZeroExtension.homotopyZeroExtensionTarget_holds,`ActualHomotopyZeroExtension)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier origin {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Wrong supplier origin {n}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "BOTH_UNCHANGED_PRESCRIBED_THICKENING_TARGETS_EXPANDED_RAW_CONSUMERS_ALL_OWNED_STD3_SAFETY_PASS"
