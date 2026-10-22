import IntegerFramingConsumers
import WindingTwists
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IntegerFramingTarget, `CircleLiftWinding, `PuncturedPhase, `PuncturedWinding, `SourceDiskCoordinates, `ActualIntegerFraming, `IntegerFramingConsumers, `WindingTwists]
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


#print axioms Poincare4D.ActualIntegerFramingObstruction.integerLoopTarget_holds
#print axioms Poincare4D.ActualIntegerFramingObstruction.integerWinding_null_iff
#print axioms Poincare4D.ActualIntegerFramingObstruction.realArgument_independent

#print axioms Poincare4D.ActualIntegerFramingObstruction.actualIntegerFramingTarget_holds
#print axioms Poincare4D.ActualIntegerFramingObstruction.exact_original_integer_framing_consumer
#print axioms Poincare4D.ActualIntegerFramingObstruction.exact_actual_extension_iff_integer_zero
#print axioms Poincare4D.ActualIntegerFramingObstruction.integer_zero_coordinate_independent
#print axioms Poincare4D.ActualIntegerFramingObstruction.integerWinding_homotopy
#print axioms Poincare4D.ActualIntegerFramingObstruction.integerWinding_standardTwist
