import FixedSheetFiniteChoiceRawConsumer
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`FixedSheetFiniteChoiceTarget, `ProcessedMixedRegion,
    `FiniteMixedCoordinateChoice, `FixedSheetFiniteChoiceMain, `FixedSheetFiniteChoiceRawConsumer,
    `AuditFixedSheetFiniteChoice]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditFixedSheetFiniteChoice
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditFixedSheetFiniteChoice
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditFixedSheetFiniteChoice then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,c) in #[
    (`Poincare4D.ActualFixedSheetFiniteChoice.finite_mixed_coordinate_choice, `Poincare4D.ActualFixedSheetTransverseStep.fixedSheetRankStepTarget_holds),
    (`Poincare4D.ActualFixedSheetFiniteChoice.finite_mixed_coordinate_choice, `Poincare4D.FiniteNativePatchFamily.master_after_coordinate_update),
    (`Poincare4D.ActualFixedSheetFiniteChoice.finite_mixed_coordinate_choice, `Poincare4D.FiniteNativePatchFamily.master_eq_prefix_of_tail_zero),
    (`Poincare4D.ActualFixedSheetFiniteChoice.finite_mixed_coordinate_choice, `Poincare4D.ActualFixedSheetFiniteChoice.processedMixedRegion_compact),
    (`Poincare4D.ActualFixedSheetFiniteChoice.finite_mixed_coordinate_choice, `Poincare4D.ActualFixedSheetFiniteChoice.processedMixedRegion_next_subset),
    (`Poincare4D.ActualFixedSheetFiniteChoice.finite_mixed_coordinate_choice, `Poincare4D.ActualFixedSheetFiniteCover.FixedSheetCoverData.pair_chart_safe),
    (`Poincare4D.ActualFixedSheetFiniteChoice.fixedSheetFiniteChoiceTarget_holds, `Poincare4D.ActualFixedSheetFiniteChoice.finite_mixed_coordinate_choice),
    (`Poincare4D.ActualFixedSheetFiniteChoice.empty_master_choice, `Poincare4D.FiniteNativePatchFamily.ordered_zero),
    (`Poincare4D.ActualFixedSheetFiniteChoice.exact_raw_fixed_sheet_finite_choice, `Poincare4D.ActualFixedSheetFiniteChoice.fixedSheetFiniteChoiceTarget_holds)] do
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
              | none => `AuditFixedSheetFiniteChoice
            if owned.contains m && !seen.contains d then pending := pending.push d
    unless found do throwError "Missing actual supplier edge through owned generated proofs {n}, {c}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "ACTUAL_FIXED_SHEET_FINITE_CHOICE_FULL_TARGET_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "LITERAL_MASTER_FAMILY_FIXED_G_ACTUAL_COORDINATE_UPDATES_EMPTY_INDEX_INCLUDED_NO_TRIPLE_CLAIM"
