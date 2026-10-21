import RawSimultaneousSignedWhitneyConsumer
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualIntersectionLabelTarget, `ActualIntersectionLabels, `RawCanonicalLabelConsumer, `SignedWhitneyFillingsTarget, `PositivePairRepresentatives, `SignedWhitneyFillings, `NativeSignedWhitneyConsumer, `RawSignedWhitneyConsumer, `PositiveEndpointEnumeration, `SimultaneousSignedWhitneyFillings, `RawSimultaneousSignedWhitneyConsumer]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do
          throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom: {n}"
        count := count+1
        counts := counts.insert moduleName (counts.getD moduleName 0+1)
        liftIO <| IO.println s!"AUDIT\t{n}\tprivate={isPrivateName n}\tinternal={n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"

#print axioms Poincare4D.SignedWhitneyFillings.signedWhitneyFillingsFinalTarget_holds
#print axioms Poincare4D.SignedWhitneyFillings.native_signed_whitney_final
#print axioms Poincare4D.SignedWhitneyFillings.fill_chosen_actual_arcs
