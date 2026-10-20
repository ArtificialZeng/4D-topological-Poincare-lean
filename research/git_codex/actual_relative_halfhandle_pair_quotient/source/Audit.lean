import ActualHalfhandlePhysicalTracePair
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualHalfhandleSourceMarks, `ActualHalfhandleMarkedPair, `ActualHalfhandlePhysicalTracePair]
  let moduleNames := env.header.moduleNames
  let constants := env.constants.toList
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in constants do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom declaration: {n}"
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"


#print axioms Poincare4D.ActualRelativeHalfhandlePairQuotient.bottomMarkedTotal_glueRel_iff

#print axioms Poincare4D.ActualRelativeHalfhandlePairQuotient.topMarkedTotal_glueRel_iff

#print axioms Poincare4D.ActualRelativeHalfhandlePairQuotient.bottomMarkedTotal_eqvGen_iff

#print axioms Poincare4D.ActualRelativeHalfhandlePairQuotient.topMarkedTotal_eqvGen_iff

#print axioms Poincare4D.ActualRelativeHalfhandlePairQuotient.bottomMarkedQuotient_iff_actual

#print axioms Poincare4D.ActualRelativeHalfhandlePairQuotient.topMarkedQuotient_iff_actual

#print axioms Poincare4D.ActualRelativeHalfhandlePairQuotient.markedBottomHomeomorph

#print axioms Poincare4D.ActualRelativeHalfhandlePairQuotient.markedTopHomeomorph

#print axioms Poincare4D.ActualRelativeHalfhandlePairQuotient.no_cross_end_quotient_eq

#print axioms Poincare4D.ActualRelativeHalfhandlePairQuotient.same_homeomorph_identifies_both_traces

#print axioms Poincare4D.ActualRelativeHalfhandlePairQuotient.markedBottomPhysicalHomeomorph

#print axioms Poincare4D.ActualRelativeHalfhandlePairQuotient.markedTopPhysicalHomeomorph

#print axioms Poincare4D.ActualRelativeHalfhandlePairQuotient.markedBottomPhysicalHomeomorph_base

#print axioms Poincare4D.ActualRelativeHalfhandlePairQuotient.markedTopPhysicalHomeomorph_base

#print axioms Poincare4D.ActualRelativeHalfhandlePairQuotient.bottom_base_old_iff_two_feet

#print axioms Poincare4D.ActualRelativeHalfhandlePairQuotient.top_base_old_iff_two_feet
