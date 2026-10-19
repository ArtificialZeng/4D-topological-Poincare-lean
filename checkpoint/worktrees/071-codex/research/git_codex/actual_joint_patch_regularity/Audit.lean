import JointKernelRegularity
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if env.header.moduleNames[idx.toNat]! == `JointKernelRegularity then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe or implementation override for {n}"
        if ci.isAxiom then throwError "Owned axiom {n}"
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{n}\t{axs}"
  if count != 2 then throwError "Expected two owned declarations, found {count}"
  liftIO <| IO.println s!"COUNT\t{count}"

set_option pp.universes true in
#check @Poincare4D.ActualJointPatchRegularity.jointFunction_noncritical_on_allKernels
#print axioms Poincare4D.ActualJointPatchRegularity.jointFunction_noncritical_on_allKernels
