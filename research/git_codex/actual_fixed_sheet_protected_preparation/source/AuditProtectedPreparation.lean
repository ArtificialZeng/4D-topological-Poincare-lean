import ProtectedPreparationConsumer
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ProtectedPreparationTarget, `ProtectedPreparationMain, `ProtectedPreparationConsumer, `AuditProtectedPreparation]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditProtectedPreparation
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditProtectedPreparation
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditProtectedPreparation then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,c) in #[
    (`Poincare4D.ActualFixedSheetProtectedPreparation.fixedSheetProtectedPreparationTarget_holds, `Poincare4D.ActualFixedSheetFiniteCover.fixedSheetFiniteCoverTarget_holds),
    (`Poincare4D.ActualFixedSheetProtectedPreparation.fixedSheetProtectedPreparationTarget_holds, `Poincare4D.ActualGenericMasterStability.genericMasterStabilityTarget_holds),
    (`Poincare4D.ActualFixedSheetProtectedPreparation.fixedSheetProtectedPreparationTarget_holds, `Poincare4D.ActualProtectedDiskReplacement.boundary_clean_common_ball),
    (`Poincare4D.ActualFixedSheetProtectedPreparation.fixedSheetProtectedPreparationTarget_holds, `Poincare4D.ActualFixedSheetFiniteChoice.fixedSheetFiniteChoiceTarget_holds),
    (`Poincare4D.ActualFixedSheetProtectedPreparation.fixedSheetProtectedPreparationTarget_holds, `Poincare4D.ActualFiniteSelfTransversality.family_relative_replacement),
    (`Poincare4D.ActualFixedSheetProtectedPreparation.fixedSheetProtectedPreparationTarget_holds, `Poincare4D.ActualFixedSheetTransverseStep.finite_original_mixed_coincidences),
    (`Poincare4D.ActualFixedSheetProtectedPreparation.fixedSheetProtectedPreparationTarget_holds, `Poincare4D.ActualFixedSheetTransverseStep.native_mixed_complementary),
    (`Poincare4D.ActualFixedSheetProtectedPreparation.original_protected_fixed_sheet_preparation, `Poincare4D.ActualFixedSheetProtectedPreparation.fixedSheetProtectedPreparationTarget_holds)] do
    let mut pending := #[n]
    let mut seen : Std.HashSet Name := {}
    let mut found := false
    while !pending.isEmpty do
      let k := pending.back!
      pending := pending.pop
      unless seen.contains k do
        seen := seen.insert k
        let some ci := env.find? k | throwError "Missing declaration {k}"
        let value := match ci with
          | .thmInfo i => some i.value
          | .defnInfo i => some i.value
          | _ => none
        if let some value := value then
          for d in value.getUsedConstants do
            if d == c then found := true
            let m := match env.getModuleIdxFor? d with
              | some idx => env.header.moduleNames[idx.toNat]!
              | none => `AuditProtectedPreparation
            if owned.contains m && !seen.contains d then pending := pending.push d
    unless found do throwError "Missing actual supplier edge through owned generated proofs {n}, {c}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "ACTUAL_PROTECTED_FIXED_SHEET_PREPARATION_FULL_RAW_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "ACTUAL_COVER_GENERIC_BOUNDARY_BALL_CHOICE_SAME_BETA_NO_MIXED_TRIPLE_CLAIM"
