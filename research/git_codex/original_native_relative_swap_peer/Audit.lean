import OriginalNativeRelativeIndexOrdering
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`NativeGradientFlowModel,`NativeRelativeGradientFlow,`NativeGradientFlowLaws,`NativeGradientRegularTransport,`NativeRelativeSard,`NativeSardTwistedGradient,`NativeFlowChartCalculus,`NativeTwistedAscent,`NativeTwistedSpheres,`NativeTwistedSphereDisjoint,`ActualNativeDisjointTwist,`NativeSeparatedTubes,`NativeModelFlowConfinement,`NativeModelFlowExits,`NativeFlowLevelComparison,`NativeNoCommonTrajectories,`ActualNativeGeneralPosition,`NativeRegularFlowDomain,`NativeThickFlowRegions,`NativeThickProjection,`NativeThickTrajectoryEntry,`NativeBoundaryFlowAvoidance,`ActualNativeTrajectoryCutoff,`NativeTwoPointRearrangement,`ActualNativePairCutoff,`ActualNativePairSwap,`OriginalNativePairSubstrip,`OriginalNativeRelativeSwap,`NativeSlabInversions,`OriginalNativeRelativeIndexOrdering]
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
#check @Poincare4D.NativeRelativeCriticalSwap.exists_original_native_relative_swap
#print axioms Poincare4D.NativeRelativeCriticalSwap.exists_original_native_relative_swap
#print axioms Poincare4D.NativeRelativeCriticalSwap.exists_native_trajectoryCutoff
#print axioms Poincare4D.NativeRelativeCriticalSwap.exists_native_pair_large_swap

#check @Poincare4D.NativeRelativeIndexOrdering.exists_original_native_relative_index_ordering
#print axioms Poincare4D.NativeRelativeIndexOrdering.exists_original_native_relative_index_ordering
