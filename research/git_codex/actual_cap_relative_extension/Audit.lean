import ActualCapRelativeExtension
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualCapRelativeExtension]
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

open Poincare4D.ActualCapRelativeExtension in
section
#print FixesOuter
#check @fixesOuter_symm
#check @zeroChildAction_mark
#check @childrenAction_mark
#check @filledExtension
#check @filledExtension_parent
#check @filledExtension_child
#check @extendCap
#check @extendCap_cap
#check @extendCap_other_cap
#check @extendCap_block
#check @extendCap_outer
#check @extendCap_outside
#check @extendCap_symm_cap
#check @extendCap_symm_outside
#check @extendCap_symm
#check @extendCap_range
#check @no_zero_port
end

#print axioms Poincare4D.ActualCapRelativeExtension.zeroChildAction_mark
#print axioms Poincare4D.ActualCapRelativeExtension.filledExtension
#print axioms Poincare4D.ActualCapRelativeExtension.extendCap
#print axioms Poincare4D.ActualCapRelativeExtension.extendCap_cap
#print axioms Poincare4D.ActualCapRelativeExtension.extendCap_other_cap
#print axioms Poincare4D.ActualCapRelativeExtension.extendCap_block
#print axioms Poincare4D.ActualCapRelativeExtension.extendCap_outer
#print axioms Poincare4D.ActualCapRelativeExtension.extendCap_outside
#print axioms Poincare4D.ActualCapRelativeExtension.extendCap_symm
#print axioms Poincare4D.ActualCapRelativeExtension.extendCap_range
