import NativeOtherArmEscapeTarget
import Lean
set_option pp.deepTerms true
set_option pp.maxSteps 100000
set_option pp.proofs false

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut count := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if env.header.moduleNames[idx.toNat]! == `NativeOtherArmEscapeTarget then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Forbidden owned declaration {n}"
        count := count+1
        liftIO <| IO.println s!"AUDIT\t{n}\t{axs}"
  if count == 0 then throwError "Empty target module"
  liftIO <| IO.println s!"TARGET_OWNED_COUNT\t{count}"
  liftIO <| IO.println "TARGET_ONLY; NO TARGET_HOLDS THEOREM ASSERTED"

open Poincare4D.NativeRelativeCriticalSwap.NativeOtherArmEscapeTargets in
#print otherArmPoint
open Poincare4D.NativeRelativeCriticalSwap.NativeOtherArmEscapeTargets in
#print closedPModelBall
open Poincare4D.NativeRelativeCriticalSwap.NativeOtherArmEscapeTargets in
#print nativeOtherArmIndexAlignmentTarget
open Poincare4D.NativeRelativeCriticalSwap.NativeOtherArmEscapeTargets in
#print nativeOtherArmFiniteEscapeTarget
open Poincare4D.NativeRelativeCriticalSwap.NativeOtherArmEscapeTargets in
#print nativeOtherArmRobustEscapeTarget
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.leftSphere_terminal
#print Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.bottom
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.nativeGoodPairAt_of_le
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.exists_native_flow_armPt_eq
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.flow_mem_indexZeroBasin_iff
#check @Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.nativeCaptured_index_zero_eq_basin
