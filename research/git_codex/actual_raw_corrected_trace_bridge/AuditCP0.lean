import RawCorrectedOneKinkCalculation
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`RawCorrectedOneKinkCalculation]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency: {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Forbidden owned declaration: {n}"
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{axs}"
  for m in owned do
    let c := counts.getD m 0
    if c == 0 then throwError "Empty coverage: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{c}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

open Poincare4D.ActualRawCorrectedTraceBridge in
section
#check @correction_one
#check @correction_one_ne_zero
#check @one_marking_normal
#check @one_corrected_center
#check @one_normal_winding
#check @child_leg
end

#print axioms Poincare4D.ActualRawCorrectedTraceBridge.correction_one
#print axioms Poincare4D.ActualRawCorrectedTraceBridge.correction_one_ne_zero
#print axioms Poincare4D.ActualRawCorrectedTraceBridge.one_marking_normal
#print axioms Poincare4D.ActualRawCorrectedTraceBridge.one_corrected_center
#print axioms Poincare4D.ActualRawCorrectedTraceBridge.one_normal_winding
#print axioms Poincare4D.ActualRawCorrectedTraceBridge.child_leg
