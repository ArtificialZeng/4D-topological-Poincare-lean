import ActualStandardPrototypeBridge
import Lean
set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Name := `ActualStandardPrototypeBridge
  let moduleNames := env.header.moduleNames
  let mut count := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if moduleNames[idx.toNat]! == owned then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency: {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Forbidden owned declaration: {n}"
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{n}\t{axs}"
  if count == 0 then throwError "Empty owned coverage"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

#check @Poincare4D.ActualStandardPrototypeBridge.childD_projection
#check @Poincare4D.ActualStandardPrototypeBridge.stdPattern_childD_point
#check @Poincare4D.ActualStandardPrototypeBridge.range_stdPattern_coface_eq_prototype
#print axioms Poincare4D.ActualStandardPrototypeBridge.childD_projection
#print axioms Poincare4D.ActualStandardPrototypeBridge.stdPattern_childD_point
#print axioms Poincare4D.ActualStandardPrototypeBridge.range_stdPattern_coface_eq_prototype

