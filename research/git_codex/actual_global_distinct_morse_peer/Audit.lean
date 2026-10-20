import ActualNonzeroShift
import OriginalDistinctFramedRealization
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let moduleNames := env.header.moduleNames
  let targets : Array Name := #[`LocalShiftShape, `LocalBumpShift, `CompactPerturbation, `NativeShiftMorseData, `ActualNativeCriticalValueShift, `ActualNonzeroShift, `FiniteShiftAvoidance, `ActualSingleCriticalValueSeparation, `ActualFiniteCriticalValueSeparation, `LocallyFiniteRealPasting, `SmoothPatchFacts, `RealBandControl, `BandPatchValues, `NativePatchMorseData, `ActualOriginalGlobalPerturbation, `ActualMorseHeightTranslation, `DistinctOriginalMorseRealization, `OriginalDistinctFramedRealization]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  let mut seen : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || ci.isAxiom || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned axiom/unsafe/partial/implementedBy {n}"
        unless seen.contains m do seen := seen.push m
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless targets.all seen.contains do throwError "Missing frozen mathematical module"
  if count < 80 then throwError "Unexpectedly small all18-owned set"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.ActualNativeCriticalValueShift.eventually_exists_local_bump_shift
#check @Poincare4D.ActualNativeCriticalValueShift.eventually_exists_actual_critical_value_shift_with_support
#check @Poincare4D.ActualNativeCriticalValueShift.exists_arbitrarily_small_nonzero_actual_shift
#check @Poincare4D.ActualFiniteCriticalValueSeparation.exists_actual_finite_critical_value_separation_with_support
#check @Poincare4D.ActualLocallyFiniteMorsePerturbation.patchFunction_eventuallyEq_piece
#check @Poincare4D.ActualLocallyFiniteMorsePerturbation.patchFunction_contMDiff
#check @Poincare4D.ActualLocallyFiniteMorsePerturbation.patch_compact_sublevels
#check @Poincare4D.ActualLocallyFiniteMorsePerturbation.patchFunction_injOn_of_bandwise
#check @Poincare4D.ActualLocallyFiniteMorsePerturbation.nativePatchMorseData
#check @Poincare4D.ActualLocallyFiniteMorsePerturbation.exists_original_global_morse_perturbation
#check @Poincare4D.MorseHeightTranslation.originalMorseDataAddConst
#check @Poincare4D.MorseHeightTranslation.originalMorseDataAddConst_neighborhoods
#check @Poincare4D.MorseHeightTranslation.originalMorseDataAddConst_critical_values_injective
#check @Poincare4D.MorseHeightTranslation.normalized_height_bounded_below
#check @Poincare4D.OriginalSmoothBufferTransport.exists_actual_distinct_original_realization
#check @Poincare4D.OriginalSmoothBufferTransport.exists_original_distinct_framed_realization

#print axioms Poincare4D.ActualNativeCriticalValueShift.eventually_exists_local_bump_shift
#print axioms Poincare4D.ActualNativeCriticalValueShift.eventually_exists_actual_critical_value_shift_with_support
#print axioms Poincare4D.ActualNativeCriticalValueShift.exists_arbitrarily_small_nonzero_actual_shift
#print axioms Poincare4D.ActualFiniteCriticalValueSeparation.exists_actual_finite_critical_value_separation_with_support
#print axioms Poincare4D.ActualLocallyFiniteMorsePerturbation.patchFunction_eventuallyEq_piece
#print axioms Poincare4D.ActualLocallyFiniteMorsePerturbation.patchFunction_contMDiff
#print axioms Poincare4D.ActualLocallyFiniteMorsePerturbation.patch_compact_sublevels
#print axioms Poincare4D.ActualLocallyFiniteMorsePerturbation.patchFunction_injOn_of_bandwise
#print axioms Poincare4D.ActualLocallyFiniteMorsePerturbation.nativePatchMorseData
#print axioms Poincare4D.ActualLocallyFiniteMorsePerturbation.exists_original_global_morse_perturbation
#print axioms Poincare4D.MorseHeightTranslation.originalMorseDataAddConst
#print axioms Poincare4D.MorseHeightTranslation.originalMorseDataAddConst_neighborhoods
#print axioms Poincare4D.MorseHeightTranslation.originalMorseDataAddConst_critical_values_injective
#print axioms Poincare4D.MorseHeightTranslation.normalized_height_bounded_below
#print axioms Poincare4D.OriginalSmoothBufferTransport.exists_actual_distinct_original_realization
#print axioms Poincare4D.OriginalSmoothBufferTransport.exists_original_distinct_framed_realization
