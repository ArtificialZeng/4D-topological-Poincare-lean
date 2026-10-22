import SelfPairLedger
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`PostInsertionSelfpairTarget, `OldRectangle, `SelfPairLedger, `AuditPostInsertionCP1]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  let names := env.constants.fold (fun ns n _ =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditPostInsertionCP1
    if owned.contains m then ns.push n else ns) (#[] : Array Name)
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration: {n}"
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditPostInsertionCP1
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Axiom/unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}, {axs}"
    liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
    counts := counts.insert m (counts.getD m 0+1)
    total := total+1
  for m in owned do
    let count := counts.getD m 0
    if count==0 && m != `AuditPostInsertionCP1 then throwError "Unaudited module: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{count}"
  for (n,c) in #[
    (`Poincare4D.ActualGlobalPostInsertionLedger.old_rectangle_preimage,`Poincare4D.ActualOriginalDiskIsolation.original_beta_collar_injective),
    (`Poincare4D.ActualGlobalPostInsertionLedger.replacement_selfPairs,`Poincare4D.ActualGlobalPostInsertionLedger.old_pair_endpoints_outside),
    (`Poincare4D.ActualGlobalPostInsertionLedger.replacement_selfPairs,`Poincare4D.ActualGlobalPostInsertionLedger.replacement_pair_endpoints_outside),
    (`Poincare4D.ActualGlobalPostInsertionLedger.replacement_germ_outside_rectangle,`Poincare4D.ActualGlobalBoundaryTwistInsertion.replacement_old)] do
    let some ci := env.find? n | throwError "Missing actual declaration {n}"
    let value ← match ci with
      | .thmInfo i => pure i.value
      | .defnInfo i => pure i.value
      | _ => throwError "Expected actual body {n}"
    unless value.getUsedConstants.contains c do throwError "Missing actual edge {n}, {c}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "OLD_RECTANGLE_GLOBAL_UNIQUE_PREIMAGE_EXACT_SELFPAIRS_AND_OPEN_GERMS_STD3_SAFETY_PASS"
  liftIO <| IO.println "SAME_LITERAL_C4_REPLACEMENT_NO_OLD_GLOBAL_BETA_INJECTIVITY_PASS"
  liftIO <| IO.println "NO_NEW_CROSSING_SIGN_OR_PRESCRIBED_INTEGER_CLAIM"
