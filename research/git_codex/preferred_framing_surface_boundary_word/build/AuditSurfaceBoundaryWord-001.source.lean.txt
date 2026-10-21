import ActualPantsConnectors
import SourceBoundaryTarget
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ActualSeifertBoundaryWord, `ActualPantsConnectors]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency: {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Forbidden owned declaration: {n}"
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{idx.toNat}\t{moduleName}\t{n}\t{axs}"
  for m in owned do
    let c := counts.getD m 0
    if c == 0 then throwError "Empty coverage: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{c}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"


namespace Poincare4D.PreferredFramingSurfaceBoundaryWord
open Set Topology DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge GeneratorSeifertSurface ActualCorrectedLongitudeAbelianNull

/-- An actual raw consumer with no successful geometry premise. This checkpoint
is the whole marked annulus and the original-base pointed paths, NOT AbNull. -/
theorem exact_marked_annulus_checkpoint (s : Bool) :
    (∀ z : Circle, sourceHopfAnnulus s (upperEnd z) =
      outsideGraph s (sourcePortBase false z)) ∧
    (∀ z : Circle, sourceHopfAnnulus s (lowerEnd z) =
      outsideGraph s (sourcePortBase true (hopfPhase s*z⁻¹))) ∧
    Nonempty ((portCircleMap s false).Homotopy ((portCircleMap s true).comp (reversedPhase s))) ∧
    Nonempty (Path (sourceBoundaryCircle s 0) (portCircleMap s false 1)) ∧
    Nonempty (Path (sourceBoundaryCircle s 0) (portCircleMap s true (hopfPhase s))) ∧
    Nonempty (Path (portCircleMap s false 1) (portCircleMap s true (hopfPhase s))) :=
  ⟨sourceHopfAnnulus_upper s,sourceHopfAnnulus_lower s,⟨portCircleHomotopy s⟩,
    ⟨leftConnector s⟩,⟨rightConnector s⟩,⟨annulusConnector s⟩⟩
end Poincare4D.PreferredFramingSurfaceBoundaryWord

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let n := `Poincare4D.PreferredFramingSurfaceBoundaryWord.exact_marked_annulus_checkpoint
  let ci ← getConstInfo n
  let axs ← collectAxioms n
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless axs.all allowed.contains do throwError "Exact CP nonstandard axioms: {axs}"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Forbidden exact CP declaration"
  liftIO <| IO.println s!"EXACT_CP_STD3_SAFETY\t{n}\t{axs}"
  liftIO <| IO.println "ACTUAL_MARKED_ANNULUS_CONNECTORS_CP_ONLY_FINAL_ABNULL_OPEN"

#print Poincare4D.PreferredFramingSurfaceBoundaryWord.exact_marked_annulus_checkpoint
#print axioms Poincare4D.PreferredFramingSurfaceBoundaryWord.sourceHopfAnnulus_lower
#print axioms Poincare4D.PreferredFramingSurfaceBoundaryWord.leftConnector
#print axioms Poincare4D.PreferredFramingSurfaceBoundaryWord.rightConnector
#print Poincare4D.ActualCorrectedLongitudeAbelianNull.SourceBoundaryAbelianNull
#check @Poincare4D.ActualCorrectedLongitudeAbelianNull.correctedLongitude_abelian_null_of_source_boundary
