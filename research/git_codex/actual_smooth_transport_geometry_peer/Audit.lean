import ActualFramedBandTransport
import OriginalSmoothBufferTransport
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let moduleNames := env.header.moduleNames
  let targets : Array Name := #[`CompactSmoothFlow, `NativeSmoothRegularFlow, `CanonicalBandLevels, `SmoothLevelTransportLaws, `ActualSmoothLevelTransport, `DiffeomorphismNormalTransport, `DiffeomorphismTubeTransport, `ActualBandBeltFraming, `ActualBandAttachingFraming, `ActualBandBeltTube, `ActualBandAttachingTube, `ActualFramedBandTransport, `OriginalMorseSlabPartition, `OriginalSmoothBufferTransport]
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
  if count < 150 then throwError "Unexpectedly small all14-owned set"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.RegularLevelSmoothTransport.contMDiff_compact_solution_family
#check @Poincare4D.RegularLevelSmoothTransport.exists_actual_smooth_regular_flow
#check @Poincare4D.RegularLevelSmoothTransport.between
#check @Poincare4D.RegularLevelSmoothTransport.between_ends
#check @Poincare4D.RegularLevelSmoothTransport.fullLevel_nonempty_iff
#check @Poincare4D.RegularLevelSmoothTransport.exists_original_morse_smooth_level_transport
#check @Poincare4D.FramedSphereTransport.transportedNormalQuotientEquiv
#check @Poincare4D.FramedSphereTransport.transportedNormalBasis_apply
#check @Poincare4D.FramedSphereTransport.transportedNormalVector_continuous
#check @Poincare4D.FramedSphereTransport.bandBeltFrame_basis
#check @Poincare4D.FramedSphereTransport.bandAttachingFrame_basis
#check @Poincare4D.FramedSphereTransport.bandBeltTube_inverse_original_coordinates
#check @Poincare4D.FramedSphereTransport.bandAttachingTube_inverse_original_coordinates
#check @Poincare4D.FramedSphereTransport.exists_original_morse_framed_band_transport
#check @Poincare4D.OriginalSmoothBufferTransport.slabLevel_initial_below
#check @Poincare4D.OriginalSmoothBufferTransport.slabLevel_regular
#check @Poincare4D.OriginalSmoothBufferTransport.critical_in_unique_slab
#check @Poincare4D.OriginalSmoothBufferTransport.closed_slabs_locallyFinite
#check @Poincare4D.OriginalSmoothBufferTransport.closed_slab_compact
#check @Poincare4D.OriginalSmoothBufferTransport.slab_upper_bound
#check @Poincare4D.OriginalSmoothBufferTransport.exists_original_realization_with_smooth_buffer_transports

#print axioms Poincare4D.RegularLevelSmoothTransport.contMDiff_compact_solution_family
#print axioms Poincare4D.RegularLevelSmoothTransport.exists_actual_smooth_regular_flow
#print axioms Poincare4D.RegularLevelSmoothTransport.between
#print axioms Poincare4D.RegularLevelSmoothTransport.between_ends
#print axioms Poincare4D.RegularLevelSmoothTransport.fullLevel_nonempty_iff
#print axioms Poincare4D.RegularLevelSmoothTransport.exists_original_morse_smooth_level_transport
#print axioms Poincare4D.FramedSphereTransport.transportedNormalQuotientEquiv
#print axioms Poincare4D.FramedSphereTransport.transportedNormalBasis_apply
#print axioms Poincare4D.FramedSphereTransport.transportedNormalVector_continuous
#print axioms Poincare4D.FramedSphereTransport.bandBeltFrame_basis
#print axioms Poincare4D.FramedSphereTransport.bandAttachingFrame_basis
#print axioms Poincare4D.FramedSphereTransport.bandBeltTube_inverse_original_coordinates
#print axioms Poincare4D.FramedSphereTransport.bandAttachingTube_inverse_original_coordinates
#print axioms Poincare4D.FramedSphereTransport.exists_original_morse_framed_band_transport
#print axioms Poincare4D.OriginalSmoothBufferTransport.slabLevel_initial_below
#print axioms Poincare4D.OriginalSmoothBufferTransport.slabLevel_regular
#print axioms Poincare4D.OriginalSmoothBufferTransport.critical_in_unique_slab
#print axioms Poincare4D.OriginalSmoothBufferTransport.closed_slabs_locallyFinite
#print axioms Poincare4D.OriginalSmoothBufferTransport.closed_slab_compact
#print axioms Poincare4D.OriginalSmoothBufferTransport.slab_upper_bound
#print axioms Poincare4D.OriginalSmoothBufferTransport.exists_original_realization_with_smooth_buffer_transports
