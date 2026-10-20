import ActualUpperLevelSimplyConnected
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`UpperBeltOpenCover, `ActualUpperLevelSimplyConnected]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom: {n}"
        count := count+1
        counts := counts.insert moduleName (counts.getD moduleName 0+1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.ActualUpperLevelPi1.BeltAnnulus
#check @Poincare4D.ActualUpperLevelPi1.beltAnnulusRadialHomeomorph
#check @Poincare4D.ActualUpperLevelPi1.beltAnnulus_pathConnected
#check @Poincare4D.ActualUpperLevelPi1.upperBeltOpen
#check @Poincare4D.ActualUpperLevelPi1.upperBeltHomeomorph
#check @Poincare4D.ActualUpperLevelPi1.upperBeltOpen_simplyConnected
#check @Poincare4D.ActualUpperLevelPi1.upperBelt_open_cover
#check @Poincare4D.ActualUpperLevelPi1.upperBeltHomeomorph_mem_exterior
#check @Poincare4D.ActualUpperLevelPi1.upperBeltOverlapHomeomorph
#check @Poincare4D.ActualUpperLevelPi1.upperBeltOverlap_pathConnected
#check @Poincare4D.ActualUpperLevelPi1.actual_outgoingLiteral_simplyConnected
#check @Poincare4D.ActualUpperLevelPi1.actual_upper_simplyConnected_of_incomingLiteral
#check @Poincare4D.ActualUpperLevelPi1.actual_surgeryAdjunction_simplyConnected
#print axioms Poincare4D.ActualUpperLevelPi1.upperBeltOverlapHomeomorph
#print axioms Poincare4D.ActualUpperLevelPi1.upperBeltOverlap_pathConnected
#print axioms Poincare4D.ActualUpperLevelPi1.actual_upper_simplyConnected_of_incomingLiteral
#print axioms Poincare4D.ActualUpperLevelPi1.actual_surgeryAdjunction_simplyConnected
