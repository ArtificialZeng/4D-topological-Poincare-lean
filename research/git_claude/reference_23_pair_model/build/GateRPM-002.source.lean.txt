import ReferencePairModel
import Lean

/-! Strict all-owned gate for CL-W11-REFERENCE-HANDLE-MODEL (contract `f78a5fb17`, frozen target `ac029303c`). It
audits ALL declarations, including private and generated ones, in the own module `ReferencePairModel` and in the frozen
target `ReferencePairModelTarget`. It THROWS on a nonstandard axiom dependency, an owned axiom, or an
unsafe/partial/implementedBy declaration, and prints the exact terminal types and axioms. The final examples re-state the
three frozen targets and the marked CP1 and CP2 facts independently. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ReferencePairModel, `ReferencePairModelTarget]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom declaration: {n}"
        count := count + 1
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

#check @Poincare4D.Geometric23Cancellation.ReferencePair.cp1Target_holds
#check @Poincare4D.Geometric23Cancellation.ReferencePair.cp2Target_holds
#check @Poincare4D.Geometric23Cancellation.ReferencePair.cp3Target_holds
#print axioms Poincare4D.Geometric23Cancellation.ReferencePair.cp1Target_holds
#print axioms Poincare4D.Geometric23Cancellation.ReferencePair.cp2Target_holds
#print axioms Poincare4D.Geometric23Cancellation.ReferencePair.cp3Target_holds
#print Poincare4D.Geometric23Cancellation.ReferencePair.cp1Target
#print Poincare4D.Geometric23Cancellation.ReferencePair.cp2Target
#print Poincare4D.Geometric23Cancellation.ReferencePair.cp3Target

/-! Independent exact examples. -/
example : Poincare4D.Geometric23Cancellation.ReferencePair.cp1Target :=
  Poincare4D.Geometric23Cancellation.ReferencePair.cp1Target_holds

example : Poincare4D.Geometric23Cancellation.ReferencePair.cp2Target :=
  Poincare4D.Geometric23Cancellation.ReferencePair.cp2Target_holds

example : Poincare4D.Geometric23Cancellation.ReferencePair.cp3Target :=
  Poincare4D.Geometric23Cancellation.ReferencePair.cp3Target_holds

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
  Poincare4D.Geometric23Cancellation Poincare4D.Geometric23Cancellation.StandardPair
  Poincare4D.Geometric23Cancellation.ReferencePair in
example : ∀ x : cyl, (x : ℝ × E2) ∈ cylBoundary ↔ ‖((cylBall x : ClosedCell 3) : E3)‖ = 1 :=
  cylBall_boundary

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
  Poincare4D.Geometric23Cancellation Poincare4D.Geometric23Cancellation.StandardPair
  Poincare4D.Geometric23Cancellation.ReferencePair in
example : (fun p => (φ2 p : Pt)) '' Set.range (beltSphereInclusion 2 3) ∩
    (fun p => (φ3 p : Pt)) '' Set.range (attachingSphereInclusion 3 2) = {incidencePoint} :=
  reference_incidence
