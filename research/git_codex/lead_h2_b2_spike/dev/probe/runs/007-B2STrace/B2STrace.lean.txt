import H2R5TargetR21
import H1Target
import OriginalNativeRelativeSwap
import DistinctOriginalMorseRealization
import NativeBridgeProducer
import NativeHighPairCancel
import CancelOriginalMorseFinal
import RelativeCancellationAssembly
import ChartIsotopy
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let theoremRoots : Array Name := #[
    `Poincare4D.CountableMorseSupplier.exists_actual_countable_decomposition_from_original_morse_data,
    `Poincare4D.OriginalSmoothBufferTransport.exists_actual_distinct_original_realization,
    `Poincare4D.ActualLocallyFiniteMorsePerturbation.exists_original_global_morse_perturbation,
    `Poincare4D.NativeRelativeCriticalSwap.exists_original_relative_gradient_strip,
    `Poincare4D.NativeRelativeCriticalSwap.exists_original_native_relative_swap,
    `Poincare4D.NativeRelativeCriticalSwap.BridgeProducer.exists_nativeGoodPair_of_original,
    `Poincare4D.NativeRelativeCriticalSwap.NativeHighPairCancel.nativeHighPairCancelTarget_holds,
    `Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse.cancelOriginalMorseTarget_holds,
    `Poincare4D.ActualRelativeCancellationAssemblyProof.relativeCancellationAssemblyTarget_holds,
    `Poincare4D.ActualFiniteChartIsotopyProof.finiteChartIsotopyTarget_holds]
  let target := `Poincare4D.ActualMarkedTubeRadiusTransport.radialTransportLaws
  for root in theoremRoots do
    let mut queue : Array Name := #[root]
    let mut parent : Std.HashMap Name Name := {}
    let mut seen : Std.HashSet Name := {}
    let mut cursor := 0
    let mut found := false
    while cursor < queue.size && !found do
      let n := queue[cursor]!
      cursor := cursor + 1
      if n == target then found := true
      else
        unless seen.contains n do
          seen := seen.insert n
          if let some ci := env.find? n then
            let mut next := ci.type.getUsedConstants
            if let some v := ci.value? (allowOpaque := true) then
              next := next ++ v.getUsedConstants
            match ci with
            | .inductInfo v => next := next ++ v.ctors.toArray
            | .recInfo v => for r in v.rules do next := next ++ r.rhs.getUsedConstants
            | _ => pure ()
            for child in next do
              unless child == root || parent.contains child do
                parent := parent.insert child n
                queue := queue.push child
    if found then
      let mut chain : Array Name := #[target]
      let mut n := target
      while n != root do
        let some p := parent[n]? | throwError "B2S_TRACE_PARENT {n}"
        chain := chain.push p
        n := p
      logInfo m!"AFFECTED {root} SHORTEST_CHAIN {chain.reverse}"
    else logInfo m!"CLEAR {root} CLOSURE {seen.size}"
