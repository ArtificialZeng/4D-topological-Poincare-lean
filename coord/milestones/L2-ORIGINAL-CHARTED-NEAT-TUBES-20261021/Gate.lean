import OriginalChartedNeatTubeFamily
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

/- This is a scoped integration-side gate for exactly the frozen seventeen
mathematical modules reviewed in e346b36af0713edf8b8d83fcfb28f4456d70b4e2.
It does not import or accept later collared-tube/halfspace developments. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array (Name × Nat) := #[
    (`OriginalRetainedParameterLoci, 2),
    (`RetainedSignScalar, 2),
    (`ActualRetainedComplementIntervals, 2),
    (`RetainedTubePieces, 61),
    (`ActualRetainedTubePieces, 1),
    (`SameTubeFiberMonotonicity, 8),
    (`EndpointCalibrationSplice, 3),
    (`WholeNeatTubeCompactControl, 4),
    (`NeatTubeData, 32),
    (`ActualOriginalNeatTube, 5),
    (`FiniteNeatTubeFamily, 45),
    (`OriginalFiniteNeatTubeFamily, 1),
    (`WholeSplicedTubeControl, 6),
    (`WholeSplicedTubePartialDiffeomorph, 2),
    (`NeatTubeAmbientChart, 18),
    (`ChartedFiniteNeatTubeFamily, 20),
    (`OriginalChartedNeatTubeFamily, 1)]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.any (fun p => p.1 == moduleName) then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do
          throwError "Nonstandard transitive axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy declaration: {n}"
        if ci.isAxiom then
          throwError "Owned axiom declaration: {n}"
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for (moduleName, expected) in owned do
    let actual := counts.getD moduleName 0
    unless actual == expected do
      throwError "Frozen owned coverage mismatch for {moduleName}: {actual}, expected {expected}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{actual}"
  unless count == 213 do
    throwError "Total frozen owned coverage mismatch: {count}, expected 213"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

#check @Poincare4D.OriginalChartedNeatTubeFamily.exists_original_charted_finite_neat_tube_family
#print axioms Poincare4D.OriginalChartedNeatTubeFamily.exists_charted_finite_neat_tube_family
#print axioms Poincare4D.OriginalChartedNeatTubeFamily.exists_original_charted_finite_neat_tube_family
