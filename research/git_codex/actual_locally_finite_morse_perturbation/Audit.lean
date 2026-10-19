import ActualOriginalGlobalPerturbation
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`LocallyFiniteRealPasting, `SmoothPatchFacts, `RealBandControl, `BandPatchValues, `NativePatchMorseData, `ActualOriginalGlobalPerturbation]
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
#check @Poincare4D.ActualLocallyFiniteMorsePerturbation.patchFunction
#print axioms Poincare4D.ActualLocallyFiniteMorsePerturbation.patchFunction

set_option pp.universes true in
#check @Poincare4D.ActualLocallyFiniteMorsePerturbation.patchFunction_eventuallyEq_piece
#print axioms Poincare4D.ActualLocallyFiniteMorsePerturbation.patchFunction_eventuallyEq_piece

set_option pp.universes true in
#check @Poincare4D.ActualLocallyFiniteMorsePerturbation.patchFunction_eventuallyEq_original
#print axioms Poincare4D.ActualLocallyFiniteMorsePerturbation.patchFunction_eventuallyEq_original

set_option pp.universes true in
#check @Poincare4D.ActualLocallyFiniteMorsePerturbation.supportUnion_closed
#print axioms Poincare4D.ActualLocallyFiniteMorsePerturbation.supportUnion_closed

set_option pp.universes true in
#check @Poincare4D.ActualLocallyFiniteMorsePerturbation.patchFunction_contMDiff
#print axioms Poincare4D.ActualLocallyFiniteMorsePerturbation.patchFunction_contMDiff

set_option pp.universes true in
#check @Poincare4D.ActualLocallyFiniteMorsePerturbation.patchFunction_critical_iff
#print axioms Poincare4D.ActualLocallyFiniteMorsePerturbation.patchFunction_critical_iff

set_option pp.universes true in
#check @Poincare4D.ActualLocallyFiniteMorsePerturbation.patchFunction_index_eq
#print axioms Poincare4D.ActualLocallyFiniteMorsePerturbation.patchFunction_index_eq

set_option pp.universes true in
#check @Poincare4D.ActualLocallyFiniteMorsePerturbation.patch_sublevel_bound
#print axioms Poincare4D.ActualLocallyFiniteMorsePerturbation.patch_sublevel_bound

set_option pp.universes true in
#check @Poincare4D.ActualLocallyFiniteMorsePerturbation.proper_of_compact_sublevels
#print axioms Poincare4D.ActualLocallyFiniteMorsePerturbation.proper_of_compact_sublevels

set_option pp.universes true in
#check @Poincare4D.ActualLocallyFiniteMorsePerturbation.patch_compact_sublevels
#print axioms Poincare4D.ActualLocallyFiniteMorsePerturbation.patch_compact_sublevels

set_option pp.universes true in
#check @Poincare4D.ActualLocallyFiniteMorsePerturbation.patchFunction_of_value_band
#print axioms Poincare4D.ActualLocallyFiniteMorsePerturbation.patchFunction_of_value_band

set_option pp.universes true in
#check @Poincare4D.ActualLocallyFiniteMorsePerturbation.patchFunction_injOn_of_bandwise
#print axioms Poincare4D.ActualLocallyFiniteMorsePerturbation.patchFunction_injOn_of_bandwise

set_option pp.universes true in
#check @Poincare4D.ActualLocallyFiniteMorsePerturbation.nativePatchMorseData
#print axioms Poincare4D.ActualLocallyFiniteMorsePerturbation.nativePatchMorseData

set_option pp.universes true in
#check @Poincare4D.ActualLocallyFiniteMorsePerturbation.exists_original_global_morse_perturbation
#print axioms Poincare4D.ActualLocallyFiniteMorsePerturbation.exists_original_global_morse_perturbation
