import NativeRelativeRearrangement
import Lean

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let moduleNames := env.header.moduleNames
  let targets : Array Name := #[`ActualCompactMorseSlab,`NativeRelativeRearrangement]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut count := 0
  let mut seen : Array Name := #[]
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || ci.isAxiom || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned axiom/unsafe/partial/implementedBy {n}"
        unless seen.contains m do seen := seen.push m
        count := count+1
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless targets.all seen.contains do throwError "Missing bounded relative helper source"
  if count < 9 then throwError "Unexpectedly small bounded consumer declaration set"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.ActualRelativeIndexOrdering.original_morse_strip
#check @Poincare4D.ActualRelativeIndexOrdering.original_critical_interior
#check @Poincare4D.ActualRelativeIndexOrdering.original_critical_set_compact
#check @Poincare4D.ActualRelativeIndexOrdering.relativeFormula_smooth
#check @Poincare4D.ActualRelativeIndexOrdering.relativeFormula_modifiedWithin
#check @Poincare4D.ActualRelativeIndexOrdering.relativeFormula_eqOn
#check @Poincare4D.ActualRelativeIndexOrdering.relativeFormula_original_end_formulas
#check @Poincare4D.ActualRelativeIndexOrdering.relativeFormula_zero
#print axioms Poincare4D.ActualRelativeIndexOrdering.original_morse_strip
#print axioms Poincare4D.ActualRelativeIndexOrdering.relativeFormula_original_end_formulas
