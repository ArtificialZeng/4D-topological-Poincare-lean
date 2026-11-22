import ARCJoinedTips
import Lean
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.H1I2.ARCJoinedTipsAudit1118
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
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.joinedTipsTarget_holds
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        ∀ {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X)
          (B : Seed N A) (C : TargetCollar N A),
          JoinedIn (exterior A) B.tip (C.axis (3*C.ε))))
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.request_outer_neighborhoods
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {X : Set (W U)}
        (N : NeatFrontier U X) (A : ArcRequest X),
        HasOuterJoinNeighborhood A (requestSource A) ∧ HasOuterJoinNeighborhood A (requestTarget A)))
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.neat_reach_of_joinedTips
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {X : Set (W U)} {A : ArcRequest X}
        (N : NeatFrontier U X) (B : Seed N A) (C : TargetCollar N A),
        JoinedIn (exterior A) B.tip (C.axis (3*C.ε)) →
        ∃ ms : List (ChartMove A), composite ms B.tip = C.axis (3*C.ε)))
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.neat_reach_for_request
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {X : Set (W U)} {A : ArcRequest X}
        (N : NeatFrontier U X) (B : Seed N A) (C : TargetCollar N A),
        ∃ ms : List (ChartMove A), composite ms B.tip = C.axis (3*C.ε)))
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.arcSiteLeaf_of_neat_transport
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        JoinedTipsTarget U → EndTarget U → ConnectorTarget U → AssemblyTarget U → ArcSiteLeaf U))
    check `Poincare4D.H1.Handle.H1I2.ARCTransport.arcSiteLeaf_of_end_connector_assembly
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        EndTarget U → ConnectorTarget U → AssemblyTarget U → ArcSiteLeaf U))
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`ARCJoinedTipsLocal, `ARCJoinedTipsTraces, `ARCJoinedTips]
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
    liftIO <| IO.println s!"JOINED TIPS MODULE {m} {counts.getD m 0}"
  liftIO <| IO.println "ARC_JOINED_TIPS_20261118 EXACT_TYPES AND OWNED_AXIOMS PASS"

#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.joinedTipsTarget_holds
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.request_outer_neighborhoods
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.neat_reach_of_joinedTips
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.neat_reach_for_request
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.arcSiteLeaf_of_neat_transport
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.arcSiteLeaf_of_end_connector_assembly
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.request_straightened_endpoint_charts
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.liftedRequestPath_joined
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.seedTip_joined_trace
#print axioms Poincare4D.H1.Handle.H1I2.ARCTransport.supplied_axis_joined_tip
end Poincare4D.H1.Handle.H1I2.ARCJoinedTipsAudit1118
