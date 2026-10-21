import NativeEndTubeNeighborhood
import Lean

#print axioms Poincare4D.NativeCancelEndTubeNeighborhood.compactTimeAvoidanceTarget_holds
#print axioms Poincare4D.NativeCancelEndTubeNeighborhood.compact_time_orbit_avoidance
#check @Poincare4D.NativeCancelEndTubeNeighborhood.compact_time_orbit_avoidance

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let origins : Array (Name × Name) := #[
    (`Flow,`Mathlib.Dynamics.Flow),
    (`Flow.cont',`Mathlib.Dynamics.Flow),
    (`isClosedMap_snd_of_compactSpace,`Mathlib.Topology.Maps.Proper.Basic),
    (`Poincare4D.NativeCancelEndTubeNeighborhood.compactTimeAvoidanceTarget,`NativeEndTubeNeighborhoodTarget)]
  for (n,expected) in origins do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration {n}"
    unless env.header.moduleNames[idx.toNat]! == expected do
      throwError "Changed provenance for {n}"
    liftIO <| IO.println s!"ORIGIN\t{n}\t{expected}"
  let owned : Array Name := #[`NativeEndTubeNeighborhoodTarget,`NativeEndTubeNeighborhood]
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let mn := env.header.moduleNames[idx.toNat]!
      if owned.contains mn then
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned axiom/unsafe/partial/implementedBy: {n}"
        let axs ←collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstd3 for {n}: {axs}"
        liftIO <| IO.println s!"AUDIT\t{n}\t{mn}\tprivate={isPrivateName n}\tgenerated={n.isInternalDetail}\t{axs}"
        counts := counts.insert mn (counts.getD mn 0+1)
        total := total+1
  for mn in owned do
    unless counts.getD mn 0>0 do throwError "No owned declaration {mn}"
    liftIO <| IO.println s!"MODULE\t{mn}\t{counts.getD mn 0}"
  liftIO <| IO.println s!"ALL_OWNED_STD3_SAFETY_PASS COUNT={total}"
  liftIO <| IO.println "EXACT_RAW_COMPACT_TIME_ORBIT_AVOIDANCE_CONSUMER_PASS"
