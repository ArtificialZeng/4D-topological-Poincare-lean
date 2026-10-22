import ExpandedPostInsertionConsumer
import AuditPostInsertionCP1
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`PostInsertionSelfpairTarget, `OldRectangle, `SelfPairLedger, `NativeGenericity, `WholeSheetLedgers, `PostInsertionAssembly, `ExpandedPostInsertionConsumer, `AuditPostInsertionCP1, `AuditGlobalPostInsertion]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditGlobalPostInsertion
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditGlobalPostInsertion
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && !(#[`AuditGlobalPostInsertion,`AuditPostInsertionCP1].contains m) then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,c) in #[
    (`Poincare4D.ActualGlobalPostInsertionLedger.old_rectangle_preimage,`Poincare4D.ActualOriginalDiskIsolation.original_beta_collar_injective),
    (`Poincare4D.ActualGlobalPostInsertionLedger.replacement_selfPairs,`Poincare4D.ActualGlobalPostInsertionLedger.old_pair_endpoints_outside),
    (`Poincare4D.ActualGlobalPostInsertionLedger.replacement_selfPairs,`Poincare4D.ActualGlobalPostInsertionLedger.replacement_pair_endpoints_outside),
    (`Poincare4D.ActualGlobalPostInsertionLedger.replacement_germ_outside_rectangle,`Poincare4D.ActualGlobalBoundaryTwistInsertion.replacement_old),
    (`Poincare4D.ActualGlobalPostInsertionLedger.nativeSelfTransverse_of_pair_germs,`Filter.EventuallyEq.mfderiv_eq),
    (`Poincare4D.ActualGlobalPostInsertionLedger.replacement_genericity,`Poincare4D.ActualGlobalPostInsertionLedger.nativeSelfTransverse_of_pair_germs),
    (`Poincare4D.ActualGlobalPostInsertionLedger.postInsertionLedger_holds,`Poincare4D.ActualGlobalPostInsertionLedger.replacement_selfPairs),
    (`Poincare4D.ActualGlobalPostInsertionLedger.postInsertionLedger_holds,`Poincare4D.ActualGlobalPostInsertionLedger.replacement_genericity),
    (`Poincare4D.ActualGlobalPostInsertionLedger.postInsertionLedger_holds,`Poincare4D.ActualGlobalPostInsertionLedger.replacement_whole_sheet_ledgers),
    (`Poincare4D.ActualGlobalPostInsertionLedger.sameFittingPostInsertionTarget_holds,`Poincare4D.ActualGlobalBoundaryTwistInsertion.extension_domain),
    (`Poincare4D.ActualGlobalPostInsertionLedger.sameFittingPostInsertionTarget_holds,`Poincare4D.ActualGlobalBoundaryTwistInsertion.actual_insertion_laws),
    (`Poincare4D.ActualGlobalPostInsertionLedger.retainedSignedPostInsertionTarget_holds,`Poincare4D.ActualTwistIncidenceLedger.retainedSignedIsolationLedgerTarget_holds),
    (`Poincare4D.ActualGlobalPostInsertionLedger.retainedSignedPostInsertionTarget_holds,`Poincare4D.ActualGlobalPostInsertionLedger.sameFittingPostInsertionTarget_holds),
    (`Poincare4D.ActualGlobalPostInsertionLedger.exact_same_fitting_postinsertion_raw_consumer,`Poincare4D.ActualGlobalPostInsertionLedger.sameFittingPostInsertionTarget_holds),
    (`Poincare4D.ActualGlobalPostInsertionLedger.exact_retained_signed_postinsertion_expanded_consumer,`Poincare4D.ActualGlobalPostInsertionLedger.retainedSignedPostInsertionTarget_holds)] do
    let some ci := env.find? n | throwError "Missing actual declaration {n}"
    let value ← match ci with
      | .thmInfo i => pure i.value
      | .defnInfo i => pure i.value
      | _ => throwError "Expected actual body {n}"
    unless value.getUsedConstants.contains c do throwError "Missing actual edge {n}, {c}"
  for (n,m) in #[
    (`Poincare4D.ActualGlobalBoundaryTwistInsertion.replacement,`PastingCore),
    (`Poincare4D.ActualGlobalBoundaryTwistInsertion.extension_domain,`ExtensionDomain),
    (`Poincare4D.ActualGlobalBoundaryTwistInsertion.actual_insertion_laws,`InsertionFinal),
    (`Poincare4D.ActualTwistIncidenceLedger.retainedSignedIsolationLedgerTarget_holds,`RetainedSignedLedger),
    (`Poincare4D.ActualImmersionSelfPairs.NativeSelfTransverse,`ActualSelfPairsTarget)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing sealed supplier {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Sealed API shadowed {n}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "BOTH_UNCHANGED_POSTINSERTION_TARGETS_AND_EXPANDED_ORIGINAL_CONSUMERS_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "SAME_FITTING_LITERAL_REPLACEMENT_SELFPAIRS_GERMS_NATIVE_GENERICITY_BOTH_WHOLE_SHEET_LEDGERS_PASS"
  liftIO <| IO.println "NO_NEW_CROSSING_SIGN_OR_PRESCRIBED_INTEGER_CLAIM"
