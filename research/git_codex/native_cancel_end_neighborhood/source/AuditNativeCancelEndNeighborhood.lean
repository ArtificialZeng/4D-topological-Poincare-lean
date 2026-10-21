import NativeCancelEndNeighborhoodConsumer
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`NativeCancelChosenTransitTarget,`NativeCancelChosenTransit,`NativeEndTubeNeighborhoodTarget,`NativeEndTubeNeighborhood,`NativeAvoidingTransitTarget,`NativeAvoidingTransit,`NativeAvoidingTransitConsumers,`NativeCancelInteriorBadSetTarget,`NativeCancelInteriorBadSet,`NativeCancelInteriorBadSetConsumer,`NativeCancelEndNeighborhoodTarget,`NativeCancelEndNeighborhood,`NativeOpenEndPairTarget,`NativeOpenEndPair,`NativeCancelEndNeighborhoodConsumer]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut total := 0
  let mut counts : Std.HashMap Name Nat := {}
  -- One complete environment scan, with the same module-provenance criterion.
  -- No namespace/name filter: private and generated declarations are retained.
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := env.header.moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Forbidden owned declaration {n}"
        counts := counts.insert moduleName (counts.getD moduleName 0+1)
        total := total+1
        liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let count := counts.getD moduleName 0
    if count == 0 then throwError "Empty owned module {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{count}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println "ACTUAL_OPEN_END_NEIGHBORHOOD_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"
