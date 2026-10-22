import LowerWhitneyExpandedConsumer
import LowerZeroCornerCoefficient
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualLowerWhitneyClass,
    `CanonicalLowerAdapter,
    `LowerCornerReadings,
    `LowerWhitneyCore,
    `LowerWhitneyExpandedConsumer,
    `LowerWhitneyFinal,
    `LowerWhitneyRepresentativeTarget,
    `LowerZeroCornerCoefficient,
    `NativeSphereTangentLift,
    `SameOriginalGamma]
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
        count := count + 1
        counts := counts.insert m (counts.getD m 0 + 1)
        liftIO <| IO.println s!"AUDIT	{n}	private={isPrivateName n}	internal={n.isInternalDetail}	{axs}"
  for m in owned do
    if counts.getD m 0 == 0 then throwError "No owned declarations: {m}"
    liftIO <| IO.println s!"MODULE	{m}	{counts.getD m 0}"
  liftIO <| IO.println s!"COUNT	{count}"

#print axioms Poincare4D.ActualLowerWhitneyRepresentative.actualLowerWhitneyRepresentativeTarget_holds
#print axioms Poincare4D.ActualLowerWhitneyRepresentative.original_actual_lower_whitney_representative
#print axioms Poincare4D.ActualLowerWhitneyRepresentative.expanded_actual_lower_whitney_representative
#print axioms Poincare4D.ActualLowerWhitneyRepresentative.actual_zero_corner_lower_coefficient
