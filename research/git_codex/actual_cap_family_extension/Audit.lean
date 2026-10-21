import ActualCapFamilyExtension
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualCapFamilyExtension]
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

open Poincare4D.ActualCapFamilyExtension in
section
#check @familyChildrenAction
#check @familyChildrenAction_mark
#check @filledFamilyExtension
#check @filledFamilyExtension_parent
#check @filledFamilyExtension_child
#check @extendFamily
#check @extendFamily_cap
#check @extendFamily_block
#check @extendFamily_outer
#check @extendFamily_outside
#check @homeomorph_ext
#check @extendFamily_symm_cap
#check @extendFamily_symm_block
#check @extendFamily_symm
#check @fixesOuter_trans
#check @extendFamily_trans
#check @extendFamily_refl
#check @extendFamily_zero
#check @extendFamily_range
#check @extendCap_commute
end

#print axioms Poincare4D.ActualCapFamilyExtension.familyChildrenAction_mark
#print axioms Poincare4D.ActualCapFamilyExtension.filledFamilyExtension
#print axioms Poincare4D.ActualCapFamilyExtension.extendFamily
#print axioms Poincare4D.ActualCapFamilyExtension.extendFamily_cap
#print axioms Poincare4D.ActualCapFamilyExtension.extendFamily_block
#print axioms Poincare4D.ActualCapFamilyExtension.extendFamily_outer
#print axioms Poincare4D.ActualCapFamilyExtension.extendFamily_outside
#print axioms Poincare4D.ActualCapFamilyExtension.homeomorph_ext
#print axioms Poincare4D.ActualCapFamilyExtension.extendFamily_symm
#print axioms Poincare4D.ActualCapFamilyExtension.extendFamily_trans
#print axioms Poincare4D.ActualCapFamilyExtension.extendFamily_refl
#print axioms Poincare4D.ActualCapFamilyExtension.extendFamily_zero
#print axioms Poincare4D.ActualCapFamilyExtension.extendFamily_range
#print axioms Poincare4D.ActualCapFamilyExtension.extendCap_commute
