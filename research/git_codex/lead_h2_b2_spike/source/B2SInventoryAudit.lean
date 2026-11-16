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

/-! Inventory audit only. No B2 statement or B2 existence proof is introduced. -/
set_option autoImplicit false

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
  let typeRoots : Array Name := #[
    `Poincare4D.Section10Skeleton.RelTriad,
    `Poincare4D.Section10Skeleton.Relative23,
    `Poincare4D.TriadContractR51.OneTriad51,
    `Poincare4D.H2R5.ChunkMorse,
    `Poincare4D.H1.H1Output]
  for n in theoremRoots do
    match env.find? n with
    | some (.thmInfo _) => pure ()
    | _ => throwError "B2S_NOT_PROVED_THEOREM {n}"
  for n in typeRoots do
    match env.find? n with
    | some (.inductInfo _) => pure ()
    | _ => throwError "B2S_NOT_STRUCTURE {n}"
  let roots := theoremRoots ++ typeRoots
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for n in roots do
    let some ci := env.find? n | throwError "B2S_UNKNOWN_ROOT {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "B2S_DISALLOWED_ROOT {n}"
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "B2S_UNKNOWN_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then throwError "B2S_UNSAFE_PARTIAL_IN_CLOSURE {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "B2S_NONSTANDARD_AXIOM {n}"
        axioms := axioms.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  logInfo m!"B2S_INVENTORY_PASS THEOREMS {theoremRoots.size} STRUCTURES {typeRoots.size} CLOSURE {seen.size} AXIOMS {axioms}"
  logInfo "B2S: NO NEW MATHEMATICAL DECLARATIONS; NO B2 PRODUCER CLAIMED"
