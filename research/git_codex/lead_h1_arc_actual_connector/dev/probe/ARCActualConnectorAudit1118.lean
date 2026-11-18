import ARCActualConnector
import Lean

open Set Function Topology TopologicalSpace Metric Filter
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.H1I2.ARCActualConnectorAudit1118
open Poincare4D.H1.Handle.H1I2
open Poincare4D.H1.Handle.H1I2.ARCTransport
open Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type: {n}"
      let actual ← Meta.inferType (← Meta.mkConstWithFreshMVarLevels n)
      unless ← Meta.isDefEq actual expected do throwError "Exact type mismatch: {n}"
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.connectorTarget_holds
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        ∀ {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X)
          (C : TargetCollar N A) (D : Prepared N A C), Nonempty (Connector D)))
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.arcSiteLeaf_of_connector_assembly
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        ConnectorTarget U → AssemblyTarget U → ArcSiteLeaf U))
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.arcSiteLeaf_of_assembly
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        AssemblyTarget U → ArcSiteLeaf U))
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.connector_height_tube
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {X : Set (W U)}
        {A : ArcRequest X} {N : NeatFrontier U X} (C : TargetCollar N A) {χ : ℝ → ℝ},
        ContDiff ℝ ∞ χ →
        ∃ r > 0, ∃ V : Set ℝ, IsOpen V ∧ Icc 0 (3*C.ε) ⊆ V ∧
          ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin C.dim)) r, ∀ s ∈ V,
            connectorPoint χ v s ∈ C.chart.target ∧
            (C.chart.symm (connectorPoint χ v s)).val ∈ A.support ∧
            connectorSlope C χ v s < 0))
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.original_seed_graph_intersection
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {X : Set (W U)}
        {A : ArcRequest X} {N : NeatFrontier U X} (C : TargetCollar N A)
        (D : Prepared N A C) (K : ActualConnectorCutoff D) (v : EuclideanSpace ℝ (Fin C.dim)),
        (∀ s ∈ Icc 0 (3*C.ε), connectorPoint K.χ v s ∈ C.chart.target) →
        (∀ t : ℝ, seedTrace D.seed t ∈ C.chart.source → ∀ s : ℝ,
          K.χ s ≠ 0 → C.chart (seedTrace D.seed t) ≠ connectorPoint K.χ v s) →
        (D.seed.core '' coreDom A.placement 1) ∩
          ((fun s => C.chart.symm (connectorPoint K.χ v s)) '' Icc 0 (3*C.ε)) = {D.seed.tip}))
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`ARCActualConnectorAxial, `ARCActualConnectorHeight,
    `ARCActualConnectorAvoid, `ARCActualConnectorParameter, `ARCActualConnector]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if owned.contains m then
        if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Rejected declaration {n}"
        for ax in ← Lean.collectAxioms n do
          unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
        counts := counts.insert m (counts.getD m 0 + 1)
  for m in owned do
    unless counts.contains m do throwError "Missing module {m}"
    liftIO <| IO.println s!"CONNECTOR MODULE {m} {counts.getD m 0}"
  for ax in ← Lean.collectAxioms
    `Poincare4D.H1.Handle.H1I2.ARCTransport.arcSiteLeaf_of_connector_assembly do
    unless allowed.contains ax do throwError "Unexpected axiom {ax} in the original consumer"
  liftIO <| IO.println "ARC_ACTUAL_CONNECTOR_20261118 EXACT_TYPES AND OWNED_AXIOMS PASS"

#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.connectorTarget_holds
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.arcSiteLeaf_of_connector_assembly
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.arcSiteLeaf_of_assembly
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.axis_height_fderiv
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.connector_height_tube
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.original_seed_graph_intersection
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.actual_connector_offset
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.smooth_clip_interval
end Poincare4D.H1.Handle.H1I2.ARCActualConnectorAudit1118
