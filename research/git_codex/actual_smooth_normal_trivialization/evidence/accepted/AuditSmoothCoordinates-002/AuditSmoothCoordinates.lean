import PrescribedNormalCompletion
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SmoothCoordinatesTarget, `SmoothBasisAlgebra, `SmoothBasisCoordinates, `SmoothCoordinatesMain, `SmoothCoordinatesConsumers, `PrescribedNormalCompletion]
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


#print axioms Poincare4D.ActualSmoothNormalTrivialization.actualSmoothNormalCoordinatesTarget_holds
#print axioms Poincare4D.ActualSmoothNormalTrivialization.exact_raw_global_smooth_trivialization_consumer
#print axioms Poincare4D.ActualSmoothNormalTrivialization.frameMatrix_inverse_contMDiffAt

#print axioms Poincare4D.ActualSmoothNormalTrivialization.actualPrescribedNormalCompletionTarget_holds
#print axioms Poincare4D.ActualSmoothNormalTrivialization.exact_raw_prescribed_normal_completion_consumer
#print axioms Poincare4D.ActualSmoothNormalTrivialization.originalCoefficient_contMDiffAt
#print axioms Poincare4D.ActualSmoothNormalTrivialization.rotatedNative_contMDiffAt
#print axioms Poincare4D.ActualSmoothNormalTrivialization.original_rotated_quotient_basis
