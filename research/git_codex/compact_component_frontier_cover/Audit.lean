import CompactComponentFrontierCover
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CompactComponentFrontierCover]
  let moduleNames := env.header.moduleNames
  let mut count := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if owned.contains moduleNames[idx.toNat]! then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom: {n}"
        count := count+1
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  if count == 0 then throwError "No owned declarations audited"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.CompactComponentFrontierCover.exists_finset_component_cover
#check @Poincare4D.CompactComponentFrontierCover.exists_finset_component_representatives
#print axioms Poincare4D.CompactComponentFrontierCover.exists_finset_component_cover
#print axioms Poincare4D.CompactComponentFrontierCover.exists_finset_component_representatives
