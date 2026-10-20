import ActualFiniteHighSlabPi1
import OriginalHighNativeStagePi1
import OriginalBoundarySeparatedSingletonDynamics
import OriginalSlabOrderedRealization
import Lean
set_option pp.universes true
set_option pp.deepTerms true
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`BoundarySeparatedOriginalRealization,`OriginalBoundarySeparatedFramedRealization,`SameOriginalCriticalWindow,`SameOriginalSingletonDynamics,`OriginalBoundarySeparatedSingletonDynamics,`ActualRegularSublevelDeformation,`ActualRegularSublevelPi1,`ActualSingletonStageCells,`NativeStageDeepSquare,`ActualNativeStageInclusion,`FiniteIndexCut,`OriginalOrderedSlabCut,`OrderedCutResident,`OrderedCutLevelAtlas,`SlabGlobalMorseProperties,`OriginalSlabOrderedRealization,`IndexedFiniteHandleCharts,`IndexedOriginalJointFamily,`ActualSameOriginalHighStage,`OriginalHighNativeStagePi1,`ActualSingletonStageConnectivity,`RegularStageConnectivity,`SameOriginalHighCrossing,`FiniteHighSlabInduction,`ActualFiniteHighSlabPi1]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut seen : Array Name := #[]
  let mut count : Nat := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome || ci.isAxiom then
          throwError "Unsafe/partial/implementedBy/owned axiom: {n}"
        count := count+1
        unless seen.contains m do seen := seen.push m
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless targets.all seen.contains do throwError "Missing owned module in final terminal imports"
  liftIO <| IO.println s!"COUNT_OWNED\t{count}"

#check @Poincare4D.BoundarySeparatedOriginalRealization.exists_actual_boundary_separated_original_realization
#print axioms Poincare4D.BoundarySeparatedOriginalRealization.exists_actual_boundary_separated_original_realization
#check @Poincare4D.SameOriginalSingletonDynamics.exists_original_boundary_separated_singleton_dynamics
#print axioms Poincare4D.SameOriginalSingletonDynamics.exists_original_boundary_separated_singleton_dynamics
#check @Poincare4D.ActualNativeStageInclusionPi1.exists_actual_native_stage_inclusion_pi1
#print axioms Poincare4D.ActualNativeStageInclusionPi1.exists_actual_native_stage_inclusion_pi1
#check @Poincare4D.ActualOrderedSlabCut.exists_original_ordered_slab_smooth_cut
#print axioms Poincare4D.ActualOrderedSlabCut.exists_original_ordered_slab_smooth_cut
#check @Poincare4D.OriginalSlabOrderedRealization.exists_original_slab_ordered_realization
#print axioms Poincare4D.OriginalSlabOrderedRealization.exists_original_slab_ordered_realization
#check @Poincare4D.OriginalHighNativeStagePi1.exists_original_high_native_stage_pi1
#print axioms Poincare4D.OriginalHighNativeStagePi1.exists_original_high_native_stage_pi1

#check @Poincare4D.ActualFiniteHighSlabPi1.actual_finite_high_slab_pi1
#print axioms Poincare4D.ActualFiniteHighSlabPi1.actual_finite_high_slab_pi1

#check @Poincare4D.ActualFiniteHighSlabPi1.actual_ordered_upper_slab_pi1
#print axioms Poincare4D.ActualFiniteHighSlabPi1.actual_ordered_upper_slab_pi1
