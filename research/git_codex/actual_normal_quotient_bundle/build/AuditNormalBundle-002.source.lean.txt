import NormalBundleConsumers
import NormalOverlap
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NormalBundleTarget, `NormalQuotientTopology, `LocalNormalCoordinates,
    `NormalBundleAtlas, `LocalNormalConsumer, `NormalBundleConsumers, `NormalOverlap]
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if owned.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned axiom/unsafe/partial/implementedBy: {n}"
        count := count+1
        counts := counts.insert m (counts.getD m 0+1)
        liftIO <| IO.println s!"AUDIT\t{n}\tprivate={isPrivateName n}\tinternal={n.isInternalDetail}\t{axs}"
  for m in owned do
    if counts.getD m 0 == 0 then throwError "No owned declarations: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{counts.getD m 0}"
  liftIO <| IO.println s!"COUNT\t{count}"

#print axioms Poincare4D.ActualNormalQuotientBundle.exact_local_native_quotient_consumer
#print axioms Poincare4D.ActualNormalQuotientBundle.nativeQuotient_open
#print axioms Poincare4D.ActualNormalQuotientBundle.normalPretrivialization_continuous
#print axioms Poincare4D.ActualNormalQuotientBundle.patchNormalLift_continuous
#print axioms Poincare4D.ActualNormalQuotientBundle.normalMk_isInducing

#print axioms Poincare4D.ActualNormalQuotientBundle.actualNormalBundleTarget_holds
#print axioms Poincare4D.ActualNormalQuotientBundle.exact_compact_native_quotient_bundle_consumer
#print axioms Poincare4D.ActualNormalQuotientBundle.normalTrivialization_change
#print axioms Poincare4D.ActualNormalQuotientBundle.normalChange_continuousOn
