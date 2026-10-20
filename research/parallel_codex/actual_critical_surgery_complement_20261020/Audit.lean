import ActualComplementDiffeomorph
import OriginalChartCrossingTrack
import ActualComplementResidents
import Lean
set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SplitCriticalComplement,`SameChartLevelCoordinates,`ActualMorseComplementChart,`ActualComplementOpenRegions,`SplitCriticalComplementSmooth,`SameChartSmoothConjugation,`ActualComplementDiffeomorph,`OriginalChartCrossingTrack,`ActualComplementResidents]
  -- Memoize the header projection: its getter maps over ALL module data.
  -- Recomputing it for every declaration made the first gate CPU-bound.
  let moduleNames := env.header.moduleNames
  let constants := env.constants.toList
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in constants do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom: {n}"
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0+1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"



set_option pp.universes true in
#check @Poincare4D.ActualCriticalSurgeryComplement.splitComplementHomeomorph
#print axioms Poincare4D.ActualCriticalSurgeryComplement.splitComplementHomeomorph

set_option pp.universes true in
#check @Poincare4D.ActualCriticalSurgeryComplement.actualMorseComplementHomeomorph
#print axioms Poincare4D.ActualCriticalSurgeryComplement.actualMorseComplementHomeomorph

set_option pp.universes true in
#check @Poincare4D.ActualCriticalSurgeryComplement.actualMorseComplement_normal_cutoff
#print axioms Poincare4D.ActualCriticalSurgeryComplement.actualMorseComplement_normal_cutoff

set_option pp.universes true in
#check @Poincare4D.ActualCriticalSurgeryComplement.actualMorseComplementDiffeomorph
#print axioms Poincare4D.ActualCriticalSurgeryComplement.actualMorseComplementDiffeomorph

set_option pp.universes true in
#check @Poincare4D.ActualCriticalSurgeryComplement.actualMorseComplementDiffeomorph_toEquiv
#print axioms Poincare4D.ActualCriticalSurgeryComplement.actualMorseComplementDiffeomorph_toEquiv

set_option pp.universes true in
#check @Poincare4D.ActualCriticalSurgeryComplement.actualChartCrossingTrack_value
#print axioms Poincare4D.ActualCriticalSurgeryComplement.actualChartCrossingTrack_value

set_option pp.universes true in
#check @Poincare4D.ActualCriticalSurgeryComplement.actualChartCrossingTrack_one
#print axioms Poincare4D.ActualCriticalSurgeryComplement.actualChartCrossingTrack_one

set_option pp.universes true in
#check @Poincare4D.ActualCriticalSurgeryComplement.incomingActualRegion_nonempty
#print axioms Poincare4D.ActualCriticalSurgeryComplement.incomingActualRegion_nonempty

set_option pp.universes true in
#check @Poincare4D.ActualCriticalSurgeryComplement.outgoingActualRegion_nonempty
#print axioms Poincare4D.ActualCriticalSurgeryComplement.outgoingActualRegion_nonempty

set_option pp.universes true in
#check @Poincare4D.ActualCriticalSurgeryComplement.continuous_actualChartCrossingTrack
#print axioms Poincare4D.ActualCriticalSurgeryComplement.continuous_actualChartCrossingTrack

set_option pp.universes true in
#check @Poincare4D.ActualCriticalSurgeryComplement.jointComplement_native_interior
#print axioms Poincare4D.ActualCriticalSurgeryComplement.jointComplement_native_interior
