import OriginalBoundaryCompatibleNeatFamily
import OriginalRetainedBoundaryHalfspace
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

/- Exact new boundary-compatible geometry only. The individual original-R
wrappers are explicitly imported in addition to the finite-family chain.
No frozen mathematics is rebuilt by this integration-side gate. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array (Name × Nat) := #[
    (`CollaredNeatTubeProducer, 23),
    (`CollaredFiniteNeatTubeFamily, 28),
    (`OriginalCollaredNeatTubeFamily, 1),
    (`RetainedCollarHalfspace, 5),
    (`ActualCollaredRetainedHalfspace, 2),
    (`SourceSafeRetainedHalfspaceChart, 23),
    (`OriginalRetainedBoundaryHalfspace, 2),
    (`BoundaryCompatibleNeatFamily, 19),
    (`OriginalBoundaryCompatibleNeatFamily, 1)]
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
  unless count == 104 do
    throwError "Total frozen owned coverage mismatch: {count}, expected 104"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

#check @Poincare4D.BoundaryCompatibleNeatFamily.exists_original_boundary_compatible_neat_family
#print axioms Poincare4D.BoundaryCompatibleNeatFamily.exists_original_boundary_compatible_neat_family
#print axioms Poincare4D.OriginalRetainedBoundaryHalfspace.exists_original_bottom_retained_halfspace_tube
#print axioms Poincare4D.OriginalRetainedBoundaryHalfspace.exists_original_top_retained_halfspace_tube
