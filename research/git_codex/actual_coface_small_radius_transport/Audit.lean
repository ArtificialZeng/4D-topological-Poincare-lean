import SmallBoundaryParameters
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NormalizedCofaceRadiusChange, `ActualCofaceRadiusTransport, `SmallFilledBoundaryTransport, `SmallBoundaryParameters]
  -- Memoize the header projection: its getter maps over ALL module data.
  -- Recomputing it for every declaration made the first gate CPU-bound.
  let moduleNames := env.header.moduleNames
  let constants := env.constants.toList
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in constants do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom: {n}"
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0+1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"


set_option pp.universes true in
#check @Poincare4D.ActualCofaceSmallRadiusTransport.smallFilledHomeomorph_normalizedCoface
#print axioms Poincare4D.ActualCofaceSmallRadiusTransport.smallFilledHomeomorph_normalizedCoface

set_option pp.universes true in
#check @Poincare4D.ActualCofaceSmallRadiusTransport.smallFilledHomeomorph_normalizedOuter
#print axioms Poincare4D.ActualCofaceSmallRadiusTransport.smallFilledHomeomorph_normalizedOuter

set_option pp.universes true in
#check @Poincare4D.ActualCofaceSmallRadiusTransport.actualSmallFilledHomeomorph
#print axioms Poincare4D.ActualCofaceSmallRadiusTransport.actualSmallFilledHomeomorph

set_option pp.universes true in
#check @Poincare4D.ActualCofaceSmallRadiusTransport.actualSmallFilledHomeomorph_sourceCoface
#print axioms Poincare4D.ActualCofaceSmallRadiusTransport.actualSmallFilledHomeomorph_sourceCoface

set_option pp.universes true in
#check @Poincare4D.ActualCofaceSmallRadiusTransport.actualSmallFilledHomeomorph_sourceOuter
#print axioms Poincare4D.ActualCofaceSmallRadiusTransport.actualSmallFilledHomeomorph_sourceOuter

set_option pp.universes true in
#check @Poincare4D.ActualCofaceSmallRadiusTransport.smallFilledHomeomorph_boundary_iff
#print axioms Poincare4D.ActualCofaceSmallRadiusTransport.smallFilledHomeomorph_boundary_iff

set_option pp.universes true in
#check @Poincare4D.ActualCofaceSmallRadiusTransport.actualSmallBoundaryHomeomorph
#print axioms Poincare4D.ActualCofaceSmallRadiusTransport.actualSmallBoundaryHomeomorph

set_option pp.universes true in
#check @Poincare4D.ActualCofaceSmallRadiusTransport.actualSmallBoundaryHomeomorph_sourceCoface
#print axioms Poincare4D.ActualCofaceSmallRadiusTransport.actualSmallBoundaryHomeomorph_sourceCoface

set_option pp.universes true in
#check @Poincare4D.ActualCofaceSmallRadiusTransport.actualSmallBoundaryHomeomorph_sourceOuter
#print axioms Poincare4D.ActualCofaceSmallRadiusTransport.actualSmallBoundaryHomeomorph_sourceOuter

set_option pp.universes true in
#check @Poincare4D.ActualCofaceSmallRadiusTransport.smallCoface_normal_re_abs_lt_ribbon
#print axioms Poincare4D.ActualCofaceSmallRadiusTransport.smallCoface_normal_re_abs_lt_ribbon
