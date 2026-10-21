import NativeCancelModel
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeCancelModel]
  let moduleNames := env.header.moduleNames
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom declaration: {n}"
        count := count+1
        liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  if count==0 then throwError "Empty owned declaration audit"
  liftIO <| IO.println s!"ALL_OWNED_COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#check @DifferentialGeometry.Topology.CancelModel.pPerturbationField
#check @DifferentialGeometry.Topology.CancelModel.qPerturbationField
#check @DifferentialGeometry.Topology.CancelModel.pPerturbationField_add_model_ne_zero_of_le
#check @DifferentialGeometry.Topology.CancelModel.qPerturbationField_add_model_ne_zero
#print axioms DifferentialGeometry.Topology.CancelModel.pPerturbationField_add_model_ne_zero_of_le
#print axioms DifferentialGeometry.Topology.CancelModel.qPerturbationField_add_model_ne_zero
