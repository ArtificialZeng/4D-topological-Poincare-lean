import ActualJointPatchProducer
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`ActualJointCorrections, `ActualJointPatch, `ActualJointPatchProducer]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut seen : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do
          throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe declaration: {n}"
        if ci.isAxiom then throwError "Unexpected axiomatic declaration: {n}"
        count := count + 1
        unless seen.contains m do seen := seen.push m
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{axs}"
  unless targets.all seen.contains do throwError "A target source module has no audited declarations"
  if count < 22 then throwError "Fewer than the expected 22 original public declarations"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.ActualThreeStratumJointPatch.jointFunction_smooth
#check @Poincare4D.ActualThreeStratumJointPatch.jointFunction_joint_compact_sublevels
#print axioms Poincare4D.ActualThreeStratumJointPatch.jointFunction_smooth
#print axioms Poincare4D.ActualThreeStratumJointPatch.jointFunction_joint_compact_sublevels
#check @Poincare4D.ActualThreeStratumJointPatch.exists_actual_joint_smooth_compact_perturbation
