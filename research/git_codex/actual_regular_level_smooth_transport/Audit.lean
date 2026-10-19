import ActualSmoothLevelTransport
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`CompactSmoothFlow, `NativeSmoothRegularFlow, `CanonicalBandLevels, `SmoothLevelTransportLaws, `ActualSmoothLevelTransport]
  let moduleNames := env.header.moduleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut seen : Array Name := #[]
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do
          throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy declaration: {n}"
        if ci.isAxiom then throwError "Unexpected owned mathematical axiom: {n}"
        count := count + 1
        unless seen.contains m do seen := seen.push m
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless targets.all seen.contains do throwError "Missing module in all-owned audit"
  if count == 0 then throwError "No owned mathematical declarations"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.RegularLevelSmoothTransport.contMDiff_compact_solution_family
#check @Poincare4D.RegularLevelSmoothTransport.exists_smooth_native_complete_family
#check @Poincare4D.RegularLevelSmoothTransport.exists_actual_smooth_regular_flow
#check @Poincare4D.RegularLevelSmoothTransport.between
#check @Poincare4D.RegularLevelSmoothTransport.between_comp
#check @Poincare4D.RegularLevelSmoothTransport.between_ends
#check @Poincare4D.RegularLevelSmoothTransport.between_comp_smooth
#check @Poincare4D.RegularLevelSmoothTransport.between_comp_isClosedEmbedding
#check @Poincare4D.RegularLevelSmoothTransport.fullLevel_nonempty_iff
#check @Poincare4D.RegularLevelSmoothTransport.exists_actual_smooth_level_transport
#check @Poincare4D.RegularLevelSmoothTransport.exists_original_morse_smooth_level_transport
#print axioms Poincare4D.RegularLevelSmoothTransport.contMDiff_compact_solution_family
#print axioms Poincare4D.RegularLevelSmoothTransport.exists_actual_smooth_regular_flow
#print axioms Poincare4D.RegularLevelSmoothTransport.between
#print axioms Poincare4D.RegularLevelSmoothTransport.exists_original_morse_smooth_level_transport
