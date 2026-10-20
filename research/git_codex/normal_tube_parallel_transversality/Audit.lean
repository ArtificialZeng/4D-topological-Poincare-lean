import ActualBandParallelSlices
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`TubeNormalReading,`CompactNormalReadingCore,
    `SmallNormalRegularValues,`ParallelSliceDifferentials,`NormalReadingDifferentials,
    `ParallelSliceNormalFrame,`NormalCoordinateChainRule,`TubeMeetingChainRule,
    `TransverseParallelSlices,`ActualBandParallelSlices]
  let externalTargets : Array Name := #[`NormalProjectionComplement]
  let moduleNames := env.header.moduleNames
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut count : Nat := 0
  let mut extCount : Nat := 0
  let mut seen : Array Name := #[]
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := moduleNames[idx.toNat]!
      if targets.contains m || externalTargets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned or external unproved axiom: {n}"
        if targets.contains m then count:=count+1 else extCount:=extCount+1
        unless seen.contains m do seen:=seen.push m
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless (targets++externalTargets).all seen.contains do throwError "Missing audited source"
  liftIO <| IO.println s!"COUNT_OWNED\t{count}"
  liftIO <| IO.println s!"COUNT_EXTERNAL_DS091\t{extCount}"

#check @Poincare4D.NormalTubeParallelTransversality.exists_small_regular_normal_value
#check @Poincare4D.NormalTubeParallelTransversality.parallelSliceFrame
#check @Poincare4D.NormalTubeParallelTransversality.tube_meeting_chain_rule
#check @Poincare4D.NormalTubeParallelTransversality.exists_small_transverse_parallel_slice
#check @Poincare4D.NormalTubeParallelTransversality.exists_small_finite_transverse_parallel_slice
#check @Poincare4D.NormalTubeParallelTransversality.actualBandParallelBeltSphere_apply
#check @Poincare4D.NormalTubeParallelTransversality.actualBandParallelBeltSphere_zero
#check @Poincare4D.NormalTubeParallelTransversality.exists_actual_band_transverse_belt_slice
#print axioms Poincare4D.NormalTubeParallelTransversality.exists_small_regular_normal_value
#print axioms Poincare4D.NormalTubeParallelTransversality.parallelSliceFrame
#print axioms Poincare4D.NormalTubeParallelTransversality.exists_small_transverse_parallel_slice
#print axioms Poincare4D.NormalTubeParallelTransversality.exists_small_finite_transverse_parallel_slice
#print axioms Poincare4D.NormalTubeParallelTransversality.exists_actual_band_transverse_belt_slice
